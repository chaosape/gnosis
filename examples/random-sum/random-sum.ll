; Handwritten LLVM target for the first Gnosis program.
target triple = "x86_64-unknown-linux-gnu"

%Node = type { i32, ptr }

declare ptr @gnosis_alloc(i64)
declare void @gnosis_release(ptr)
declare i32 @gnosis_rng_open()
declare i32 @gnosis_rng_draw(i32, ptr)
declare i32 @gnosis_rng_close(i32)
declare i64 @gnosis_stdout_write(ptr, i64)

define i32 @random_sum(i32 %count) {
entry:
  %scratch = alloca i32
  %rng = call i32 @gnosis_rng_open()
  %opened = icmp sge i32 %rng, 0
  br i1 %opened, label %build, label %error

build:
  %head = phi ptr [ null, %entry ], [ %cell, %publish ]
  %left = phi i32 [ %count, %entry ], [ %remaining, %publish ]
  %done = icmp eq i32 %left, 0
  br i1 %done, label %close, label %allocate

allocate:
  %end = getelementptr %Node, ptr null, i64 1
  %size = ptrtoint ptr %end to i64
  %cell = call ptr @gnosis_alloc(i64 %size)
  %failed = icmp eq ptr %cell, null
  br i1 %failed, label %rollback, label %draw

draw:
  %status = call i32 @gnosis_rng_draw(i32 %rng, ptr %scratch)
  %ok = icmp eq i32 %status, 0
  br i1 %ok, label %publish, label %discard

publish:
  %x = load i32, ptr %scratch
  store i32 %x, ptr %cell
  %link = getelementptr %Node, ptr %cell, i32 0, i32 1
  store ptr %head, ptr %link
  %remaining = sub i32 %left, 1
  br label %build

discard:
  ; The uninitialized cell has no valid link to follow.
  call void @gnosis_release(ptr %cell)
  br label %rollback

rollback:
  call void @release_list(ptr %head)
  call i32 @gnosis_rng_close(i32 %rng)
  br label %error

close:
  %status.close = call i32 @gnosis_rng_close(i32 %rng)
  %closed = icmp eq i32 %status.close, 0
  br i1 %closed, label %run, label %close_error

close_error:
  call void @release_list(ptr %head)
  br label %error

run:
  %total = call i64 @sum(ptr %head)
  call void @release_list(ptr %head)
  %result = call i32 @write_sum(i64 %total)
  ret i32 %result

error:
  ret i32 1
}

; At most 2^32 - 1 signed i32 values. Every partial sum fits in i64.
define internal i64 @sum(ptr %head) {
entry:
  br label %loop
loop:
  %p = phi ptr [ %head, %entry ], [ %next, %read ]
  %acc = phi i64 [ 0, %entry ], [ %total, %read ]
  %empty = icmp eq ptr %p, null
  br i1 %empty, label %done, label %read
read:
  %x = load i32, ptr %p
  %wide = sext i32 %x to i64
  %total = add i64 %acc, %wide
  %link = getelementptr %Node, ptr %p, i32 0, i32 1
  %next = load ptr, ptr %link
  br label %loop
done:
  ret i64 %acc
}

define internal void @release_list(ptr %head) {
entry:
  br label %loop
loop:
  %p = phi ptr [ %head, %entry ], [ %next, %release ]
  %empty = icmp eq ptr %p, null
  br i1 %empty, label %done, label %release
release:
  %link = getelementptr %Node, ptr %p, i32 0, i32 1
  %next = load ptr, ptr %link
  call void @gnosis_release(ptr %p)
  br label %loop
done:
  ret void
}

; Fill from the end. The longest line has a sign, 19 digits and LF.
define internal i32 @write_sum(i64 %total) {
entry:
  %buf = alloca [21 x i8]
  %lf = getelementptr i8, ptr %buf, i64 20
  store i8 10, ptr %lf
  %negative = icmp slt i64 %total, 0
  %negated = sub i64 0, %total
  %magnitude = select i1 %negative, i64 %negated, i64 %total
  br label %digits

digits:
  %value = phi i64 [ %magnitude, %entry ], [ %quotient, %digits ]
  %end = phi i64 [ 20, %entry ], [ %pos, %digits ]
  %pos = sub i64 %end, 1
  %rem = urem i64 %value, 10
  %digit = trunc i64 %rem to i8
  %ascii = add i8 %digit, 48
  %slot = getelementptr i8, ptr %buf, i64 %pos
  store i8 %ascii, ptr %slot
  %quotient = udiv i64 %value, 10
  %done = icmp eq i64 %quotient, 0
  br i1 %done, label %sign, label %digits

sign:
  br i1 %negative, label %minus, label %write
minus:
  %start = sub i64 %pos, 1
  %prefix = getelementptr i8, ptr %buf, i64 %start
  store i8 45, ptr %prefix
  br label %write

write:
  %offset = phi i64 [ %pos, %sign ], [ %start, %minus ], [ %next, %advance ]
  %remaining = sub i64 21, %offset
  %ptr = getelementptr i8, ptr %buf, i64 %offset
  %accepted = call i64 @gnosis_stdout_write(ptr %ptr, i64 %remaining)
  %progress = icmp sgt i64 %accepted, 0
  %within = icmp ule i64 %accepted, %remaining
  %valid = and i1 %progress, %within
  br i1 %valid, label %advance, label %error
advance:
  %next = add i64 %offset, %accepted
  %complete = icmp eq i64 %next, 21
  br i1 %complete, label %success, label %write
success:
  ret i32 0
error:
  ret i32 1
}
