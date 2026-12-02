import RamifiedMixedPrimitive
import PairSumFibers

/-! The two pairings of the same four-cube seed at the prime seven. -/

namespace ThreeCubesResearch.RamifiedMixedSeven
open RamifiedCancellation RamifiedMixedSelector RamifiedMixedPrimitive
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem classify : ∀ d J u w : ZMod 7,
    u^2-3*d*u+9*d^2=6*J^2-5*d^2 → w^3+d*(6*J^2-5*d^2)=2 →
    w=0 ∧ ((d^3=1 ∧ J=0 ∧ (u=0 ∨ u=3*d)) ∨
      (d^3= -1 ∧ u=5*d ∧ (J=2*d ∨ J= -2*d))) := by decide +kernel

private theorem no_primary : ∀ d J x : ZMod 7,
    ((d^3=1 ∧ J=0) ∨ (d^3= -1 ∧ (J=2*d ∨ J= -2*d))) →
    x^3+(J+2*d-x)^3+(-J-d)^3≠2 := by decide +kernel

private theorem secondary_only : ∀ d J x : ZMod 7,
    ((d^3=1 ∧ J=0) ∨ (d^3= -1 ∧ (J=2*d ∨ J= -2*d))) →
    x^3+(J-d-x)^3+(-J+2*d)^3=2 → d^3= -1 ∧ J=2*d := by decide +kernel

private theorem reduced {u d w J n : ℤ} (fs : firstSquare u d J)
    (input : n=core u d w) (n7 : n≡2 [ZMOD 7]) :
    (w:ZMod 7)=0 ∧ (((d:ZMod 7)^3=1 ∧ (J:ZMod 7)=0 ∧ ((u:ZMod 7)=0 ∨ (u:ZMod 7)=3*d)) ∨
    ((d:ZMod 7)^3= -1 ∧ (u:ZMod 7)=5*d ∧ ((J:ZMod 7)=2*d ∨ (J:ZMod 7)= -2*d))) := by
  have eq := (first_iff u d J).1 fs
  have n2 : (n:ZMod 7)=2 := (ZMod.intCast_eq_intCast_iff _ 2 7).2 n7
  have form : n=w^3+d*(6*J^2-5*d^2) := by rw [input]; unfold core; rw [eq]
  apply classify
  · simpa using congrArg (Int.castRingHom (ZMod 7)) eq
  · rw [←n2]; simpa using congrArg (Int.castRingHom (ZMod 7)) form.symm

theorem exclude_two {u d w J x y : ℤ} (fs : firstSquare u d J)
    (n7 : core u d w≡2 [ZMOD 7]) (pair : x+y=J+2*d) :
    core u d w≠x^3+y^3+(w-J-d)^3 := by
  obtain ⟨w0,possible⟩ := reduced fs rfl n7
  have cases : ((d:ZMod 7)^3=1 ∧ (J:ZMod 7)=0) ∨
    ((d:ZMod 7)^3= -1 ∧ ((J:ZMod 7)=2*d ∨ (J:ZMod 7)= -2*d)) := by rcases possible with h|h <;> tauto
  intro rep
  apply no_primary d J x cases
  have eq := (ZMod.intCast_eq_intCast_iff _ 2 7).2 n7
  rw [rep,show y=J+2*d-x by omega] at eq; push_cast at eq
  simpa [w0] using eq

/-- The opposite sign is obtained by negating the entire integral witness. -/
theorem exclude_five {u d w J x y : ℤ} (fs : firstSquare u d J)
    (n7 : core u d w≡5 [ZMOD 7]) (pair : x+y=J+2*d) :
    core u d w≠x^3+y^3+(w-J-d)^3 := by
  have neg : core (-u) (-d) (-w)= -core u d w := by unfold core; ring
  have f : firstSquare (-u) (-d) (-J) := by unfold firstSquare at *; linear_combination fs
  have e : core (-u) (-d) (-w)≡2 [ZMOD 7] := by rw [neg]; change core u d w%7=5 at n7; change _%7=2; omega
  intro rep
  apply exclude_two (x:= -x) (y:= -y) f e (by omega)
  rw [neg]; linear_combination -rep

/-- Swapping the constant d and −2d switches the shift to `w−J+2d`.
For targets 2 modulo seven this forces a common coordinate residue modulo 49. -/
theorem alternate_two {u d w J x y : ℤ} (fs : firstSquare u d J) (n7 : core u d w≡2 [ZMOD 7])
    (pair : x+y=J-d) (rep : core u d w=x^3+y^3+(w-J+2*d)^3) :
    7∣w ∧ (u:ZMod 7)=5*d ∧ (d:ZMod 7)^3= -1 ∧ 49∣J-2*d := by
  obtain ⟨w0,pos⟩ := reduced fs rfl n7
  have cases : ((d:ZMod 7)^3=1 ∧ (J:ZMod 7)=0) ∨
    ((d:ZMod 7)^3= -1 ∧ ((J:ZMod 7)=2*d ∨ (J:ZMod 7)= -2*d)) := by rcases pos with h|h <;> tauto
  have eq := (ZMod.intCast_eq_intCast_iff _ 2 7).2 n7
  rw [rep,show y=J-d-x by omega] at eq; push_cast at eq
  obtain ⟨d3,J2⟩ := secondary_only d J x cases (by simpa [w0] using eq)
  have u5 : (u:ZMod 7)=5*d := by
    rcases pos with h|h
    · exact ((show (1:ZMod 7)≠ -1 by decide) (h.1.symm.trans d3)).elim
    · exact h.2.1
  have dunit : (d:ZMod 7)≠0 := by
    intro dz
    exact (show (0:ZMod 7)^3≠ -1 by decide) (dz ▸ d3)
  have z7 : (7:ZMod 7)=0 := by decide
  have du : (7:ℤ)∣2*u-3*d := by apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1; push_cast; rw [u5]; linear_combination (d:ZMod 7)*z7
  have jh : (7:ℤ)∣J-2*d := by apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1; push_cast; rw [J2]; ring
  obtain ⟨b,hb⟩ := du
  obtain ⟨c,hc⟩ := jh
  have eq2 : 24*c*(J+2*d)=7*(b^2-d^2) := by
    apply mul_left_cancel₀ (show (7:ℤ)≠0 by decide)
    unfold firstSquare at fs
    linear_combination -fs+(2*u-3*d+7*b)*hb -24*(J+2*d)*hc
  have c0 : (c:ZMod 7)=0 := by
    have q : (24:ZMod 7)*(c:ZMod 7)*((J:ZMod 7)+2*d)=7*((b:ZMod 7)^2-(d:ZMod 7)^2) := by simpa using congrArg (Int.castRingHom (ZMod 7)) eq2
    have q' : (96:ZMod 7)*(d:ZMod 7)*(c:ZMod 7)=0 := by rw [J2,show (7:ZMod 7)=0 by decide] at q; linear_combination q
    exact (mul_eq_zero.mp q').resolve_left (mul_ne_zero (by decide) dunit)
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 c0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 w0,u5,d3,⟨l,by omega⟩⟩


/-- Exact criterion for the alternate pairing of the same constant coordinates. -/
theorem secondary_iff (u d w J : ℤ) :
    (∃ x y : ℤ, x+y=J-d ∧ core u d w=x^3+y^3+(w-J+2*d)^3) ↔
    ∃ v : ℤ, v≡J-d [ZMOD 2] ∧
    3*(J-d)*v^2=4*residual u d-(J-d)^3+(J-2*d)^3+3*(J-2*d)*(2*w-J+2*d)^2 := by
  rw [show w-J+2*d=w+(-(J-2*d)) by ring,show 2*w-J+2*d=2*w+(-(J-2*d)) by ring]
  change (∃ x y : ℤ, x+y=J-d ∧ w^3+residual u d=x^3+y^3+(w+(-(J-2*d)))^3) ↔ _
  rw [prescribed_pair]
  constructor <;> rintro ⟨v,h,e⟩ <;> exact ⟨v,h,by linear_combination e⟩

/-- At both omitted residues the alternate family has a 7-adic solution,
obtained by scaling the integer solution with n=19. -/
theorem local_alternate (n : ℤ) (res : n≡2 [ZMOD 7] ∨ n≡5 [ZMOD 7]) :
    ∃ d u J w x y : ℤ_[7], (2*u-3*d)^2+47*d^2=24*J^2 ∧
      n=core u d w ∧ x+y=J-d ∧ n=x^3+y^3+(w-J+2*d)^3 := by
  let F : Polynomial ℤ := Polynomial.C 19*Polynomial.X^3-Polynomial.C n
  have lift (a : ℤ) (z : ((19*a^3-n:ℤ):ZMod 7)=0) (unit : ((57*a^2:ℤ):ZMod 7)≠0) :
      ∃ l : ℤ_[7], 19*l^3=n := by
    obtain ⟨l,h,_⟩ := PairSumFibers.hensel_simple F a (by simpa [F] using z) (by
      have e : F.derivative.eval a=57*a^2 := by
        simp only [F,Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero,
          Polynomial.derivative_C_mul,Polynomial.derivative_X_pow,Polynomial.eval_mul,
          Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]; norm_num; ring
      rw [e]; exact unit)
    refine ⟨l,?_⟩
    simp only [F,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,sub_eq_zero] at h
    simpa using h
  have ex : ∃ l : ℤ_[7], 19*l^3=n := by
    rcases res with r|r
    · apply lift (-1) _ (by decide); push_cast; rw [(ZMod.intCast_eq_intCast_iff _ 2 7).2 r]; decide
    · apply lift 1 _ (by decide); push_cast; rw [(ZMod.intCast_eq_intCast_iff _ 5 7).2 r]; decide
  obtain ⟨l,hl⟩ := ex
  refine ⟨l,5*l,2*l,0,3*l,-2*l,by ring,?_,by ring,?_⟩
  · unfold core; linear_combination -hl
  · linear_combination -hl

/-- The alternate rule gives a primitive input/output pair at an integer
simultaneously congruent to 3 modulo 9 and 2 modulo 7. -/
theorem numerical_witness :
    (2742344589685604810441771028:ℤ)=core 386 (-53) 1399718411 ∧
    (2742344589685604810441771028:ℤ)=(-1127626526)^3+1127626375^3+1399718509^3 ∧
    firstSquare 386 (-53) (-204) ∧ (2742344589685604810441771028:ℤ)≡2 [ZMOD 7] ∧
    (2742344589685604810441771028:ℤ)≡3 [ZMOD 9] := by unfold firstSquare; decide

end ThreeCubesResearch.RamifiedMixedSeven
