namespace Examples.Refusals

executions
  def immediate = runs [[]] [bufferNew 8 = 1, bufferFree 1] returns 0
  ensures first : immediate
end

(* The logical count includes every refusal, even beyond signed i32.
   A perpetual refusal need never return. *)
loops
  def retry = before [] buffer 8 start waiting
    replies bufferNew [~1, 1]
    step waiting [bufferNew 8 = ~1] to waiting
    step waiting [bufferNew 8 = 1, bufferFree 1] to done
    finish done after [] returns count bufferNew = ~1 mod i32
  end
  ensures failures : retry
end
