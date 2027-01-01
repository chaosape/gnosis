namespace Devices.BufferSlot
api [empty, live, retired]
  initial empty
  operation reserve : [i64] -> i64
  operation release : [i64] -> unit
  step busy : empty reserve 8 = ~1 to empty
  step acquire : empty reserve 8 = 1 to live
  step drop : live release 1 = unit to retired
  def lifecycle = path [busy, acquire, drop] to retired
  ensures usable : lifecycle
end
