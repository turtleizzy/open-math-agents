import Dec27UnscaledWindow
import LocalSolutions

/-! Comparing the unscaled approximation and the missing absolute bound with
the original signed predicate. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors SumOfThreeCubes

variable {n m S : ℤ} {A D C : Vec ℤ}

theorem Result.decode (h : Result n m S A D C) :
    n+N n A*N n D*error n S A D C =
      (S-N n A)^3+(S-N n D)^3+(N n A+N n D-S)^3 := by
  unfold error
  linear_combination prod_eq h.product

theorem Result.short (h : Result n m S A D C) (hs : |error n S A D C| < |m|) :
    IsSumOfThreeCubes n := by
  have he : error n S A D C = 0 := by
    by_contra hn
    exact hs.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ((abs_dvd_abs ..).mpr h.mod))
  have e := h.decode
  rw [he,mul_zero,add_zero] at e
  exact ⟨_,_,_,e⟩

def Approx (n : ℤ) : Prop :=
  ∀ m : ℤ, m≠0 → ∀ K D : ℤ, 0<D →
    ∃ S A B C, K < |S| ∧ Result n (3*m) S A B C ∧
      0 < |error n S A B C| ∧ D*|error n S A B C| < |S|

theorem iff_relative (hn : n≠0) :
    Approx n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro a
    apply (LocalSolutions.finite_iff n).mp
    intro m hm
    obtain ⟨S,A,D,C,_,r,_⟩ := a m (by exact_mod_cast hm) 0 1 one_pos
    have e := congrArg (Int.cast (R:=ZMod m)) r.decode
    have h : (error n S A D C : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ((dvd_mul_left _ _).trans r.mod)
    rw [Int.cast_add,Int.cast_mul,h,mul_zero,add_zero] at e
    push_cast at e
    exact ⟨_,_,_,e⟩
  intro a m hm K D hd
  unfold Int.ModEq at a
  have h : 0 < (D:ℝ) := by exact_mod_cast hd
  obtain ⟨S,A,B,C,k,row,lo,hi⟩ := window hn (by omega) (by omega) hm K
    (by positivity : (0:ℝ)<1/D)
  have ns : (S:ℝ)≠0 := by intro e;rw [e,div_zero] at lo;exact lo.false
  have lt := (abs_of_pos lo).trans_lt hi
  rw [abs_div] at lt
  have he := (div_lt_div_iff₀ (abs_pos.mpr ns) h).mp lt
  rw [one_mul,_root_.mul_comm] at he
  have ne : (↑(error n S A B C):ℝ)≠0 := by intro e;rw [e,zero_div] at lo;exact lo.false
  exact ⟨S,A,B,C,k,row,abs_pos.mpr (by exact_mod_cast ne),by exact_mod_cast he⟩

theorem original_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, n≠0 → Approx n → IsSumOfThreeCubes n := by
  constructor
  · exact fun H n hn h => (H n).mpr ((iff_relative hn).mp h)
  intro H n
  constructor
  · rintro ⟨a,b,c,h⟩
    apply (LocalSolutions.finite_iff n).mp
    intro m _
    refine ⟨a,b,c,?_⟩
    rw [h]
    simp
  intro h
  by_cases hn : n=0
  · exact ⟨0,0,0,by simp [hn]⟩
  exact H n hn ((iff_relative hn).mpr h)

#print axioms iff_relative
#print axioms Result.short
#print axioms original_iff
end ThreeCubesResearch.Unscaled
