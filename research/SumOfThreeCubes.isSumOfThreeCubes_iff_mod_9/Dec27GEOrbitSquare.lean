import Dec27GEOrbitFinite
import PairSumFibers

/-! The square class needed at a prescribed prime can be protected by
only four residue digits. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit
open Polynomial PairSumFibers

def V (N a : ℤ) := 4*N-1-4*(N-1+a-a^3)^3

def Choice (q : ℕ) [Fact q.Prime] (N a : ℤ) : Prop :=
  (¬(q:ℤ)∣a^3+1) ∧ (q=3 → (3:ℤ)∣a) ∧
    ∀ d : ℤ, 3*d ≡ V N a [ZMOD (q:ℤ)^4] → IsSquare (d:ℤ_[q])

variable {q : ℕ} [Fact q.Prime] {N a b d : ℤ}

theorem Choice.move (h : Choice q N a) (e : b ≡ a [ZMOD (q:ℤ)^4]) : Choice q N b := by
  have m := ((e.pow 3).add_right 1).of_dvd
    (show (q:ℤ)∣(q:ℤ)^4 from dvd_pow_self _ (by decide))
  refine ⟨fun z => h.1 (m.dvd_iff.mp z),?_,fun d hd => h.2.2 _ (hd.trans ?_)⟩
  · intro he
    subst q
    exact (e.of_dvd (show (3:ℤ)∣((3:ℕ):ℤ)^4 by decide)).dvd_iff.mpr (h.2.1 rfl)
  unfold V
  exact Int.ModEq.sub_left _ ((((e.add_left (N-1)).sub (e.pow 3)).pow 3).mul_left 4)

theorem root (hq : 3≤q) (w : ZMod q) (hw : w≠0) (e : w^2=d) :
    IsSquare (d:ℤ_[q]) := by
  have h2 : (2:ZMod q)≠0 := by
    simpa using (show ((2:ℕ):ZMod q)≠0 from
      fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  let f : ℤ[X] := X^2-C d
  obtain ⟨y,h,_⟩ := hensel_simple (p:=q) f w.val
    (by simp [f,e]) (by simpa [f,derivative_X_pow] using mul_ne_zero h2 hw)
  exact (isSquare_iff_exists_sq _).mpr ⟨y,(sub_eq_zero.mp (by simpa [f] using h :
    y^2-(d:ℤ_[q])=0)).symm⟩

theorem square_two (d : ℤ) (h : d%8=1) : IsSquare (d:ℤ_[2]) := by
  obtain ⟨r,e⟩ := (show (8:ℤ) ∣ d-1 by omega)
  let f : ℤ[X] := X+2*X^2-C r
  have A : f.eval r=r+2*r^2-r := by simp [f]
  have B : f.derivative.eval r=1+2*(2*r) := by simp [f]
  obtain ⟨y,g,_⟩ := hensel_simple (p:=2) f r
    (by rw [A];push_cast;simp [show (2:ZMod 2)=0 by decide])
    (by rw [B];push_cast;simp [show (2:ZMod 2)=0 by decide])
  have z : y+2*y^2-r=0 := by simpa [f,map_ofNat] using g
  have a : (d:ℤ_[2])-1=8*r := by exact_mod_cast e
  exact (isSquare_iff_exists_sq _).mpr ⟨1+4*y,by linear_combination a-8*z⟩

theorem at_two (N : ℤ) : Choice 2 N 0 := by
  refine ⟨by decide,by decide,?_⟩
  intro d hd
  have e : V N 0 % 8=3 := by
    have t : ∀ n : ZMod 8, 4*n-1-4*(n-1+0-0^3)^3=3 := by decide
    apply (ZMod.intCast_eq_intCast_iff _ 3 8).mp
    unfold V
    push_cast
    exact t _
  unfold Int.ModEq at hd
  apply square_two
  norm_num at hd
  omega

theorem away (hq : 5≤q) (h7 : q≠7) (N : ℤ) : ∃ a : ℤ, Choice q N a := by
  obtain ⟨a,w,e,t,z⟩ := parameter_exists q hq h7 N
  have n3 : (3:ZMod q)≠0 := by simpa using small hq 3 (by decide) (by decide)
  refine ⟨a.val,?_,by omega,?_⟩
  · intro h
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    exact e (by simpa using h')
  intro d hd
  have m := (ZMod.intCast_eq_intCast_iff _ _ q).mpr
    (hd.of_dvd (dvd_pow_self _ (by decide)))
  unfold V at m
  push_cast at m
  rw [ZMod.natCast_zmod_val] at m
  exact root (q:=q) (by omega) w t (by apply mul_left_cancel₀ n3; linear_combination z-m)

#print axioms square_two
#print axioms away
end ThreeCubesResearch.GURec.State.Shift.Orbit
