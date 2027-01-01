namespace Test.Commands
import Gnosis.Cli

cli
  case "show"
    flag "-v" = "--verbose"
    value "-o" = "--output"
    operands 1 or more
  end
  case "remote"
    case "add" operands 1 to 2 end
    case "list" flag "-v" = "--verbose" operands 0 end
  end
end

executions
  def quiet = runs [["remote","list"]] [streamPutText 1 "list" = 0] returns 0
  def details = runs [["remote","list","-v"], ["remote","list","--verbose"]]
    [streamPutText 1 "list!" = 0] returns 0
  ensures listing : (quiet and details)
end

exits
  def early = forall argv on cli exit
    display to 1 returns 0 on failure 1
    diagnostic to 2 returns 1
  ensures startup : early
end
