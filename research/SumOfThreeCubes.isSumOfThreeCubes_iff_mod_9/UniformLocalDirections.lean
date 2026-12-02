import UniformCenterResidue
import CubicResidueLifts
import Mathlib.Data.Nat.Factorization.Induction

/-! Prime-power lifting and CRT for tangent values at a single center. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentPencil TangentLifts

def Admits (n : ℤ) (P : Point ℤ) (g : ℕ) (e : ℤ) (m : ℕ) : Prop :=
  ∃ U : Point (ZMod m), mix (n:ZMod m) (reduce m P) U=0 ∧ U 3=0 ∧
    third (n:ZMod m) (reduce m P) U 3=(g:ZMod m)*(e:ZMod m)

private def Suitable (n : ℤ) (P : Point ℤ) (g : ℕ) (e : ℤ) (m : ℕ) : Prop :=
  ∃ U : Point ℤ, mix n P U=0 ∧ U 3=0 ∧ (m:ℤ)∣g*e-third n P U 3

private theorem residue_eq {n : ℤ} {P U : Point ℤ} {m g : ℕ} {e : ℤ} :
    (m:ℤ)∣g*e-third n P U 3 ↔
      third (n:ZMod m) (reduce m P) (reduce m U) 3=(g:ZMod m)*(e:ZMod m) := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero,eq_comm]
  exact ⟨fun h => (congrFun (reduce_third m n P U) 3).symm.trans h,
    fun h => (congrFun (reduce_third m n P U) 3).trans h⟩

private theorem reduces {n : ℤ} {P : Point ℤ} {m g : ℕ} {e : ℤ}
    (h : Suitable n P g e m) : Admits n P g e m := by
  obtain ⟨U,ht,hu,hd⟩ := h
  refine ⟨reduce m U,?_,by simp [reduce,hu],residue_eq.1 hd⟩
  rw [←reduce_mix,ht,Int.cast_zero]

private theorem integral {n : ℤ} {P : Point ℤ} (prim : PrimitiveNumerators P) {m g : ℕ}
    (hm : m≠0) {e : ℤ} (h : Admits n P g e m) : Suitable n P g e m := by
  obtain ⟨V,ht,hw,hd⟩ := h
  let J : Point (ZMod 1) := fun _ => 0
  obtain ⟨U,hu,h3,red,_⟩ := TangentDirectionCRT.two hm (by decide : 1≠0) (Nat.coprime_one_right _)
    n P prim V J ht (Subsingleton.elim _ _) hw rfl
  exact ⟨U,hu,h3,residue_eq.2 (red.symm ▸ hd)⟩

private theorem combine {n : ℤ} {P : Point ℤ} (prim : PrimitiveNumerators P)
    {a b g : ℕ} {e : ℤ} (ha : a≠0) (hb : b≠0) (hab : a.Coprime b)
    (h₁ : Admits n P g e a) (h₂ : Admits n P g e b) : Admits n P g e (a*b) := by
  obtain ⟨U,hU,u0,ud⟩ := h₁
  obtain ⟨V,hV,v0,vd⟩ := h₂
  obtain ⟨W,hW,w0,wa,wb⟩ := TangentDirectionCRT.two ha hb hab n P prim U V hU hV u0 v0
  have cop : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using hab)
  apply reduces
  refine ⟨W,hW,w0,?_⟩
  rw [Nat.cast_mul]
  exact cop.mul_dvd (residue_eq.2 (wa.symm ▸ ud)) (residue_eq.2 (wb.symm ▸ vd))

private theorem scale_third (n : ℤ) (P U : Point ℤ) (s : ℤ) :
    third n P (scale s U) 3=third n P U 3*s^3 := by simp [third,scale,surface,mix]; ring

private theorem raise {n : ℤ} {P : Point ℤ} (prim : PrimitiveNumerators P)
    {p g : ℕ} {e : ℤ} (hp : p.Prime) (hg : g=1 ∨ g=3) (he : IsCoprime (p:ℤ) e)
    (z : ℕ) (h : Admits n P g e (if p=3 then g*9 else p)) :
    Admits n P g e (p^z) := by
  have g0 : g≠0 := by omega
  have hd : (if p=3 then g*9 else p)≠0 := by split <;> first | exact Nat.mul_ne_zero g0 (by decide) | exact hp.ne_zero
  obtain ⟨U,hU,hu,⟨k,hk⟩⟩ := integral prim hd h
  let D := third n P U 3
  have scaled (s : ℤ) (hs : (p:ℤ)^z∣(g:ℤ)*e-D*s^3) : Admits n P g e (p^z) := by
    apply reduces
    refine ⟨scale s U,?_,by simp [scale,hu],?_⟩
    · unfold mix at hU ⊢
      simp only [scale]
      linear_combination s*hU
    · rw [scale_third,Nat.cast_pow]
      exact hs
  by_cases ep : p=3
  · subst p
    simp at hk
    let f := e-9*k
    have eq : D=(g:ℤ)*f := by dsimp [D,f]; linear_combination -hk
    have ec : (f:ZMod 3)=e := by simp [f,show (9:ZMod 3)=0 by decide]
    have hu' : IsCoprime (3:ℤ) f := (ZMod.coe_int_isUnit_iff_isCoprime ..).1
      (ec ▸ (ZMod.coe_int_isUnit_iff_isCoprime ..).2 he)
    obtain ⟨s,_,hs⟩ := CubicResidueLifts.at_three hu' (show (9:ℤ)∣e-f from ⟨k,by dsimp [f]; ring⟩) z
    apply scaled s
    rw [eq,show (g:ℤ)*e-(g:ℤ)*f*s^3=(g:ℤ)*(e-f*s^3) by ring]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega : z≤z+2)).trans hs) _
  · rw [if_neg ep] at hk
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    have cpg : IsCoprime (p:ℤ) (g:ℤ) := by
      rcases hg with rfl|rfl
      · exact isCoprime_one_right
      · apply pp.coprime_iff_not_dvd.2
        intro h
        exact ep ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (by exact_mod_cast h))
    have ed : (p:ℤ)∣(g:ℤ)*e-D := ⟨k,hk⟩
    have cpd : IsCoprime (p:ℤ) D := by
      have eq : ((D:ℤ):ZMod p)=(g:ZMod p)*(e:ZMod p) := by
        have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ed
        push_cast at hh; exact (sub_eq_zero.1 hh).symm
      apply (ZMod.coe_int_isUnit_iff_isCoprime ..).1
      rw [eq]
      simpa only [Int.cast_natCast] using ((ZMod.coe_int_isUnit_iff_isCoprime ..).2 cpg).mul ((ZMod.coe_int_isUnit_iff_isCoprime ..).2 he)
    obtain ⟨s,_,hs⟩ := CubicResidueLifts.away_three hp ep cpd ed z
    exact scaled s ((pow_dvd_pow _ (by omega : z≤z+1)).trans hs)

theorem of_local {n : ℤ} {P : Point ℤ} (prim : PrimitiveNumerators P) {g : ℕ}
    (hg : g=1 ∨ g=3) {e : ℤ} {m : ℕ} (hm : m≠0) (he : IsCoprime (m:ℤ) e)
    (hl : ∀ p : ℕ, p.Prime → p∣m → Admits n P g e (if p=3 then g*9 else p)) :
    Admits n P g e m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨fun _ => 0,Subsingleton.elim _ _,rfl,Subsingleton.elim _ _⟩
  | prime_pow p z hp hz =>
    have hd := dvd_pow_self p hz.ne'
    have cp : IsCoprime (p:ℤ) e := by
      obtain ⟨k,hk⟩ := hd
      rw [hk,Nat.cast_mul] at he
      exact he.of_mul_left_left
    exact raise prim hp hg cp z (hl _ hp hd)
  | coprime a b ha hb hab ihA ihB =>
    rw [Nat.cast_mul] at he
    exact combine prim (by omega) (by omega) hab
      (ihA (by omega) he.of_mul_left_left (fun p hp hd => hl _ hp (dvd_mul_of_dvd_left hd b)))
      (ihB (by omega) he.of_mul_left_right (fun p hp hd => hl _ hp (dvd_mul_of_dvd_right hd a)))

#print axioms of_local
end ThreeCubesResearch.UniformPrimeProgressions
