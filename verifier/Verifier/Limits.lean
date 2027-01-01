import Logic.Certificate.BoundedInput

namespace Gnosis.Verifier.Limits

def depth : Nat := 10000
def payload : Nat := 1048576

def read (path : System.FilePath) := Logic.Certificate.Input.readBounded path false

def describe := s!"bytes per file {Logic.Certificate.Input.maxBytes}, entry fuel {depth}, replay bytes per request {payload}"

/-- CLI diagnostics only. The checker returns evidence exclusively on success. -/
def status (message : String) : UInt32 :=
  if ["limit exceeded", "budget exceeded", "budget exhausted", "fuel exhausted"].any
      (fun m => message.contains m) then 3
  else if message.contains "unsupported" then 2 else 1

end Gnosis.Verifier.Limits
