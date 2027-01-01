namespace Devices.Newline
api [waiting, sent]
  initial waiting
  operation offer : [i32, i64] -> i32
  step refused : waiting offer 1 10 = ~1 to waiting
  step accepted : waiting offer 1 10 = 0 to sent
  def sends = path [accepted] to sent
  ensures available : sends
end
