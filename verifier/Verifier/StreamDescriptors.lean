import Verifier.DescriptorModel

/-! Recover the SL descriptor trace by interpreting the same closed R
traversal as the memory proof, with descriptor cursors. -/
namespace Gnosis.Verifier.Stream.Copy

theorem Protocol.Admitted.descriptors {cap n cs r} (path : Protocol.Admitted cap n cs r) :
    Descriptors cs :=
  (Descriptor.exact cs).mp (Descriptor.fromSession path)

theorem Session.descriptors {cap n cs r} (path : Session cap n cs r) : Descriptors cs :=
  Protocol.Admitted.descriptors path.proves

end Gnosis.Verifier.Stream.Copy
