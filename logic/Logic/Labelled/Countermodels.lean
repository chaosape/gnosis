import Logic.Labelled.Transport
import Logic.Countermodels

namespace Logic.Labelled

theorem noDuplication {L} (a : L) : Not (Derives .full [.atom a] (.tensor (.atom a) (.atom a))) :=
  fun p => Logic.noDuplication 0 (p.toNat (fun _ => 0))

theorem noDiscard {L} (a : L) : Not (Derives .full [.atom a] .one) :=
  fun p => Logic.noDiscard 0 (p.toNat (fun _ => 0))

theorem noPromotion {L} (a : L) : Not (Derives .full [.atom a] (.bang (.atom a))) :=
  fun p => Logic.noPromotion 0 (p.toNat (fun _ => 0))

theorem consistency {L} (a : L) : Not (Derives .full [] (.atom a)) :=
  fun p => Logic.consistency 0 (p.toNat (fun _ => 0))

theorem zeroConsistency {L} : Not (Derives (Atom := L) .full [] .zero) :=
  fun p => Logic.zeroConsistency (p.toNat (fun _ => 0))

end Logic.Labelled
