namespace Devices.Indicator
api [ready]
  initial ready
  operation put : [i32, i64] -> i32
  step accept : ready put 1 65 = 0 to ready
  step refuse : ready put 1 65 = ~1 to ready

  def retry = path [refuse, accept] to ready
  ensures possible : retry
end
