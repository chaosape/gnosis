namespace Binary.Pairs
import Gnosis.Scan

cli
  operands 1 or more
  ensures parsing : admitted -> parsed
end

(* These entry claims also exclude allocation and file access. *)
executions
  def lf = [streamPutByte 1 10 = 0]
  def synopsis = [streamPutText 1 "usage: pairs [-h] [--usage] [--] INPUT..." = 0] ++ lf
  def usage = runs [["--usage"]] synopsis returns 0
  def broken = runs [["--usage"]] [
    streamPutByte 1 117 = ~1,
    streamPutText 1 "sage: pairs [-h] [--usage] [--] INPUT..." = 0
  ] ++ lf returns 1
  def page = runs [["-h"], ["--help"]] synopsis ++ lf ++
    [streamPutText 1 "Count adjacent zero bytes." = 0] ++ lf ++ lf ++
    [streamPutText 1 "Arguments:" = 0] ++ lf ++
    [streamPutText 1 "  INPUT  A file or - for standard input." = 0] ++ lf ++ lf ++
    [streamPutText 1 "Options:" = 0] ++ lf ++
    [streamPutText 1 "  -h, --help   Show this help and exit." = 0] ++ lf ++
    [streamPutText 1 "      --usage  Show the usage line and exit." = 0] ++ lf returns 0
  def missing = runs [[], ["--"]] [
    streamPutText 2 "usage: pairs [-h] [--usage] [--] INPUT..." = 0, streamPutByte 2 10 = 0,
    streamPutText 2 "pairs: missing argument INPUT" = 0, streamPutByte 2 10 = 0,
    streamPutText 2 "Try 'pairs --help' for more information." = 0, streamPutByte 2 10 = 0
  ] returns 1
  ensures display : (page and (usage and broken))
  ensures rejected : missing
end

spec occurrences
  def zeroByte (b : byte) : prop = b in [0]
  def previousZero (prior : bytes) : prop = previous zeroByte prior default false
  forall input : bytes
  requires length input < 9223372036854775808
  ensures zeros = count b in input where zeroByte b
  ensures high = count b in input where b = 255
  ensures pairs = count b in input where (previousZero prior and b = 0)
end

paths
  flags []
  block occurrences 0 1 2 error failed
  def refused = operands any [bufferNew 2 = ~1] returns 7
  ensures base : refused
end

(* Runs of three zero bytes count twice. Pairs do not span inputs. *)
fold
  def counts = foreach operands nonempty using occurrences
    with buffer success and output any
    sum i64 fields [pairs]
    to 1 separator 44 newline 10
    label operand totals ",all"
    on input error report and continue
    on output error report and stop
  ensures overlapping : counts
end

exits
  def early = forall argv on cli exit
    display to 1 returns 0 on failure 1
    diagnostic to 2 returns 1
  ensures startup : early
end
