namespace Devices.Request
api [idle, pending, ready, failed, invalid]
  initial idle
  operation submit : [i64] -> bool
  operation poll : [] -> i32
  operation collect : [] -> unit

  step start : idle submit 1 = true to pending
  step busy : idle submit 1 = false to idle
  step wait : pending poll = 0 to pending
  step finish : pending poll = 1 to ready
  step error : pending poll = ~1 to failed
  step take : ready collect = unit to idle
  step recover : failed collect = unit to idle

  def safe = invariant [idle, pending, ready, failed]
  def success = path [start, wait, finish, take] to idle
  def failure = path [busy, start, error, recover] to idle
  ensures lifecycle : (safe and (success and failure))
end
