import Dec29FXFiveTables

/-! Second base point at five and the last two residue classes in
the five-adic construction. -/

namespace ThreeCubesResearch.FX.Rec.Five

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

def fixed : Point (ZMod 625) := ⟨443,182,1⟩

theorem root_fixed :
    (182:ZMod 625)^2= -1 ∧ fixed.x= -fixed.y ∧
    fixed.x^3+fixed.y^3+1=fixed.l*fixed.x*fixed.y := by decide +kernel

def start : J := (⟨3,2,1⟩,⟨0,1,4⟩)

theorem start_returns : run 66 start = start := by decide +kernel

def labels (a : ℕ) := ((label start (2+13*a)).2,(label start (7+13*a)).2)

theorem slopes : [0,1,2,3,4].map labels = List.replicate 5 (1,3) := by
  decide +kernel

def lift (j : ℕ) := (((step (R:=ZMod 125))^[j-1]) (⟨68,57,1⟩ : Point (ZMod 125))).x
def pair (a : ℕ) := (lift (2+13*a),lift (7+13*a))

theorem lifts : [0,1,2,3,4].map pair =
    [(57,27),(7,2),(82,102),(32,77),(107,52)] := by decide +kernel

theorem move : (step^[65]) fixed=⟨443,557,251⟩ := by decide +kernel

#print axioms root_fixed
#print axioms start_returns
#print axioms slopes
#print axioms lifts
#print axioms move

end ThreeCubesResearch.FX.Rec.Five
