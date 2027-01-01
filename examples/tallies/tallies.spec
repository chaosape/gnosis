namespace Examples.Tallies

executions
  def immediate = runs [[]] [bufferNew 8 = 1, streamPutByte 1 10 = 0, bufferFree 1] returns 0
  ensures example : immediate
end

(* Allocation and output can each fail arbitrarily often.
   Only failures of the output service contribute to the status. *)
loops
  def send = before [] buffer 8 start reserve
    replies bufferNew [~1, 1]
    replies streamPutByte [~1, 0]
    step reserve [bufferNew 8 = ~1] to reserve
    step reserve [bufferNew 8 = 1] to emit
    step emit [streamPutByte 1 10 = ~1] to emit
    step emit [streamPutByte 1 10 = 0] to done
    measure requests = count bufferNew mod i32
    measure refusals = count bufferNew = ~1 mod i32
    measure writes = count streamPutByte mod i32
    finish done after [bufferFree 1] returns count streamPutByte = ~1 mod i32
    balance requests = refusals + 1
    balance writes = count + 1
  end
  ensures accounted : send
end
