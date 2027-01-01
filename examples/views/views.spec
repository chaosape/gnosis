namespace Examples.Views

memory preserveHigh
  limit 10
  def positive = runs 4294967299 returns 4294967809 clean
  def negative = runs ~1 returns ~4294966783 clean
  ensures both : (positive and negative)
end
