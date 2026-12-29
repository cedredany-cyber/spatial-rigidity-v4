module

public import DKSpatial.Principal
public import DKSpatial.UpperBase

@[expose] public section

namespace G160
noncomputable def len (p : Placement) (e : Fin 18) : ℝ :=
  (p (endpoints e).1 0 - p (endpoints e).2 0)^2 +
  (p (endpoints e).1 1 - p (endpoints e).2 1)^2 +
  (p (endpoints e).1 2 - p (endpoints e).2 2)^2
def OntoRates (p : Placement) : Prop :=
  ∀ g : Fin 18 → ℝ, ∃ v : Placement, ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = g e
end G160
