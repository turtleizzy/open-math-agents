import Dec30CBTurnCyclic

/-! The oriented Pell action and the two congruence conditions forced by individual local cubes. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

variable {w : ℤ}

namespace Anchor

variable (p : Anchor w)

def F (e : p.Sol) := e.x-(p.a+2*p.c)*e.y
def G (e : p.Sol) := e.x+(p.a+2*p.b)*e.y
def left (e : p.Sol) := p.a*p.F e*p.G e
def middle (e : p.Sol) := p.b*(p.F e)^2
def right (e : p.Sol) := p.c*(p.G e)^2
def bottom (e : p.Sol) := p.d*p.F e*p.G e

def Lands (e : p.Sol) := Full (3*w) (p.left e) (p.middle e) (p.right e) (p.bottom e)

theorem orbit (e : p.Sol) :
    Row (3*w) (p.left e) (p.middle e) (p.right e) (p.bottom e) := by
  have h : p.left e+p.middle e+p.right e =
      (p.a+p.b+p.c)*(e.x^2-p.disc*e.y^2) := by
    unfold left middle right F G
    have i : p.disc=p.a^2-4*p.b*p.c := rfl
    linear_combination (p.a+p.b+p.c)*e.y^2*i
  constructor
  · rw [h,p.row.level,e.prop,mul_one]
  unfold left middle right bottom
  linear_combination (p.F e)^3*(p.G e)^3*p.row.cube

theorem split (e : p.Sol) :
    p.scalar e ≡ p.F e [ZMOD w] ∧ p.scalar e ≡ p.G e [ZMOD w] := by
  exact ⟨Int.modEq_of_dvd ⟨-3*e.y,by unfold scalar F;linear_combination -e.y*p.row.level⟩,
    Int.modEq_of_dvd ⟨3*e.y,by unfold scalar G;linear_combination e.y*p.row.level⟩⟩

theorem residue_F (e : p.Sol) : (p.F e:ZMod 9)=e.x := by
  unfold F
  push_cast
  rw [p.ar,p.cr,show (7:ZMod 9)+2*1=0 by decide]
  ring

theorem residue_G (e : p.Sol) : (p.G e:ZMod 9)=e.x+6*e.y := by
  unfold G
  push_cast
  rw [p.ar,p.br,show (7:ZMod 9)+2*4=6 by decide]

theorem equation (e : p.Sol) : (e.x:ZMod 9)^2-6*e.y^2=1 := by
  have r := congrArg (Int.cast (R:=ZMod 9)) e.prop
  push_cast at r
  rwa [p.discriminant] at r

theorem vanish (e : p.Sol) : (3:ZMod 9)*e.y=0 ↔ 3∣e.y := by
  have s : (3:ZMod 9)*e.y=((3*e.y:ℤ):ZMod 9) := by push_cast;rfl
  rw [s,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

abbrev ready (x y : ZMod 9) := 7*x*(x+6*y)=1 ∧ 4*x^2=1 ∧ (x+6*y)^2=1

theorem choices : ∀ x y : ZMod 9, x^2-6*y^2=1 → 3*y≠0 → ready x y ∨ ready x (-y) := by
  decide +kernel

theorem necessary : ∀ x y : ZMod 9, x^2-6*y^2=1 → 3*y=0 → ∀ t : ZMod 9, t^3≠4*x^2 := by
  decide +kernel

theorem mod_nine (e : p.Sol) (h : ready e.x e.y) :
    9∣p.left e-1 ∧ 9∣p.middle e-1 ∧ 9∣p.right e-1 := by
  have z {x : ℤ} (i : (x:ZMod 9)=1) : 9 ∣ x-1 := by
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast;exact i.symm))
  exact ⟨z (by unfold left;push_cast;rw [p.ar,p.residue_F,p.residue_G];exact h.1),
    z (by unfold middle;push_cast;rw [p.br,p.residue_F];exact h.2.1),
    z (by unfold right;push_cast;rw [p.cr,one_mul,p.residue_G];exact h.2.2)⟩

variable {p} {e : p.Sol}

theorem Test.orient (h : p.Test e) :
    ∃ f : p.Sol, (f=e ∨ f=e⁻¹) ∧ p.Test f ∧ ready f.x f.y := by
  rcases choices _ _ (p.equation e) (fun g => h.1 ((p.vanish e).mp g)) with i|i
  · exact ⟨e,.inl rfl,h,i⟩
  exact ⟨e⁻¹,.inr rfl,h.inv,by rw [Pell.Solution₁.x_inv,Pell.Solution₁.y_inv,Int.cast_neg];exact i⟩

theorem Lands.test (h : p.Lands e) : p.Test e := by
  obtain ⟨_,m,c⟩ := h
  constructor
  · obtain ⟨t,d⟩ := m.2 2
    have j : 9∣p.middle e-t^3 := dvd_trans ⟨w^2,by ring⟩ d
    have i : (t:ZMod 9)^3=4*e.x^2 := by
      have b := (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (Int.modEq_iff_dvd.mpr j)
      push_cast at b
      unfold middle at b
      push_cast at b
      rwa [p.br,p.residue_F] at b
    exact fun a => necessary _ _ (p.equation e) ((p.vanish e).mpr a) _ i
  obtain ⟨t,d⟩ := c.2 1
  have j : w∣p.right e-t^3 := dvd_trans ⟨3,by ring⟩ d
  have i : CubeMod w (p.right e) := ⟨t,Int.modEq_of_dvd j⟩
  apply CubeMod.unsquare _ (p.scalar_inv e)
  apply CubeMod.change _ ((p.split e).2.pow 2).symm
  rcases p.cw with ⟨k,f⟩|⟨k,f⟩
  · exact i.change (Int.modEq_of_dvd ⟨-k*(p.G e)^2,
      by unfold right;linear_combination -(p.G e)^2*f⟩)
  exact i.minus.change (Int.modEq_of_dvd ⟨k*(p.G e)^2,
    by unfold right;linear_combination (p.G e)^2*f⟩)

#print axioms orbit
#print axioms Test.orient
#print axioms Lands.test
end Anchor

end Turn

end ThreeCubesResearch.Bridge
