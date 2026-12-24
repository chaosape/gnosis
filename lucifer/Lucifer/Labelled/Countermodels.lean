import Lucifer.Labelled.Transport
import Lucifer.Countermodels

namespace Lucifer.Labelled

theorem noDuplication {L} (a : L) : Not (Derives .full [.atom a] (.tensor (.atom a) (.atom a))) :=
  fun p => Lucifer.noDuplication 0 (p.toNat (fun _ => 0))

theorem noDiscard {L} (a : L) : Not (Derives .full [.atom a] .one) :=
  fun p => Lucifer.noDiscard 0 (p.toNat (fun _ => 0))

theorem noPromotion {L} (a : L) : Not (Derives .full [.atom a] (.bang (.atom a))) :=
  fun p => Lucifer.noPromotion 0 (p.toNat (fun _ => 0))

theorem consistency {L} (a : L) : Not (Derives .full [] (.atom a)) :=
  fun p => Lucifer.consistency 0 (p.toNat (fun _ => 0))

theorem zeroConsistency {L} : Not (Derives (Atom := L) .full [] .zero) :=
  fun p => Lucifer.zeroConsistency (p.toNat (fun _ => 0))

end Lucifer.Labelled
