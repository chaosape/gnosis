namespace Devices.Poller
api [free, queued, working, done, error]
  initial free
  operation enqueue : [i64] -> bool
  operation check : [] -> i32
  operation take : [] -> unit

  step start : free enqueue 1 = true to queued
  step wait : queued check = 0 to working
  step finish : working check = 1 to done
  step fail : working check = ~1 to error
  step receive : done take = unit to free
  step reset : error take = unit to free

  def ok = path [start, wait, finish, receive] to free
  def fault = path [start, wait, fail, reset] to free
  ensures both : (ok and fault)
end
