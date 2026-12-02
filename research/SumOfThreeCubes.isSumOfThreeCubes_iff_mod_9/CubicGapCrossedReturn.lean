import CubicGapChordSelection
import CubicGapSeeds
import TangentPencil

/-! Exact simultaneous elimination of both input denominator prime supports
on the returning Pell orbit. The arithmetic elimination hypothesis is a
single fixed common-prime bound on the chosen conic. -/
namespace ThreeCubesResearch.CubicGapCrossedReturn
open CubicPath TangentPencil PrimeDenominatorForms CubicGapDirections CubicGapOrbit CubicGapReturn

/-- Apply one of the six permutations to the three numerators. -/
def permute {R : Type*} (σ : Equiv.Perm (Fin 3)) (P : Point R) : Point R :=
  Fin.snoc (fun i : Fin 3 => P (σ i).castSucc) (P 3)

@[simp] theorem permute_last {R : Type*} (σ : Equiv.Perm (Fin 3)) (P : Point R) :
    permute σ P 3=P 3 := by exact Fin.snoc_last (α:=fun _ : Fin 4 => R) (P 3) (fun i : Fin 3 => P (σ i).castSucc)

@[simp] theorem permute_first {R : Type*} (σ : Equiv.Perm (Fin 3)) (P : Point R) (i : Fin 3) :
    permute σ P i.castSucc=P (σ i).castSucc := by simp [permute]

theorem permute_on {σ : Equiv.Perm (Fin 3)} {n : ℤ} {P : Point ℤ} (h : On n P) :
    On n (permute σ P) := by
  have sum (T : Point ℤ) : (∑ i : Fin 3, T i.castSucc^3)=T 0^3+T 1^3+T 2^3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  change _ = n*(permute σ P 3)^3
  rw [←sum,permute_last]
  simp only [permute_first]
  calc
    _ = ∑ i : Fin 3, P i.castSucc^3 := Equiv.sum_comp σ (fun i => P i.castSucc^3)
    _ = _ := (sum P).trans h

def input (W : ℤ→ℤ→Point ℤ) (x y s t : ℤ) := W (x+s) (y+t)
def old (W : ℤ→ℤ→Point ℤ) (s t x y : ℤ) := (input W x y s t 3)*(input W x y (-s) (-t) 3)
def crossed (W : ℤ→ℤ→Point ℤ) (n s t x y : ℤ) (σ : Equiv.Perm (Fin 3)) :=
  chord n (input W x y s t) (permute σ (input W x y (-s) (-t)))

theorem crossed_on {n : ℤ} {W : ℤ→ℤ→Point ℤ} (on : ∀ x y, On n (W x y))
    (s t x y : ℤ) (σ : Equiv.Perm (Fin 3)) : On n (crossed W n s t x y σ) :=
  chord_on (on ..) (permute_on (on ..))

private theorem magnitudes {H m e : ℤ} (large : |H|+|e|+1 < |m|) :
    H < |m+e| ∧ H < |m-e| ∧ abs (|m+e|-|m-e|)=2*|e| := by
  have hb := le_abs_self H
  have hH := abs_nonneg H
  have h₁ := le_abs_self e
  have h₂ := neg_le_abs e
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm] at large
    rw [abs_of_nonneg (by omega : 0 ≤ m+e),abs_of_nonneg (by omega : 0 ≤ m-e)]
    refine ⟨by omega,by omega,?_⟩
    rw [show m+e-(m-e)=2*e by ring,abs_mul]
    norm_num
  · rw [abs_of_neg hm] at large
    rw [abs_of_neg (by omega : m+e<0),abs_of_neg (by omega : m-e<0)]
    refine ⟨by omega,by omega,?_⟩
    rw [show -(m+e)- -(m-e)= -(2*e) by ring,abs_neg,abs_mul]
    norm_num

/-- Both raw input values are large, have the fixed gap and are coprime to
every crossed chord denominator. In particular each old prime valuation in
each normalized output denominator is zero. -/
theorem return_congr {a b c d s t u v n : ℤ} (W : ℤ→ℤ→Point ℤ)
    (den : ∀ x y, W x y 3=form a b c d x y)
    (nf : Nonvanishing a b c d)
    (positive : 0<hessian a b c d s t) (ns : ¬IsSquare (hessian a b c d s t))
    (nz : u≠0 ∨ v≠0) (content : polar a b c d s t u v-3*form a b c d s t≠0)
    (gap : polar a b c d s t u v+form a b c d s t≠0)
    {R : ℤ} (rpos : 0<R)
    (clean : ∀ σ : Equiv.Perm (Fin 3), IsCoprime (old W s t u v) (crossed W n s t u v σ 3))
    (respect : ∀ (N x y : ℤ), x≡u [ZMOD N] → y≡v [ZMOD N] → ∀ σ : Equiv.Perm (Fin 3),
      crossed W n s t x y σ 3≡crossed W n s t u v σ 3 [ZMOD N])
    (elim : ∀ x y : ℤ, polar a b c d s t x y=polar a b c d s t u v →
      ∀ σ : Equiv.Perm (Fin 3), ∀ p : ℕ, p.Prime → (p:ℤ)∣old W s t x y →
        (p:ℤ)∣crossed W n s t x y σ 3 → (p:ℤ)∣R)
    (prim : PrimitivePair a b c d u v s t) (H : ℤ) :
    ∃ x y : ℤ, x≡u [ZMOD R] ∧ y≡v [ZMOD R] ∧ PrimitivePair a b c d x y s t ∧
      polar a b c d s t x y=polar a b c d s t u v ∧
      H < |input W x y s t 3| ∧ H < |input W x y (-s) (-t) 3| ∧
      abs (|input W x y s t 3|-|input W x y (-s) (-t) 3|)=
        2*|polar a b c d s t u v+form a b c d s t| ∧
      ∀ σ : Equiv.Perm (Fin 3), IsCoprime (old W s t x y) (crossed W n s t x y σ 3) := by
  let f := form a b c d
  let level := polar a b c d s t u v
  let w := level-3*f s t
  let e := level+f s t
  let K := 2*e
  let N := R*w^2*K^2
  have wn : w≠0 := content
  have kn : K≠0 := mul_ne_zero (by decide) gap
  have npos : 0<N := mul_pos (mul_pos rpos (sq_pos_of_ne_zero wn)) (sq_pos_of_ne_zero kn)
  have rN : R∣N := ⟨w^2*K^2,by dsimp [N]; ring⟩
  have wN : w∣N := ⟨R*w*K^2,by dsimp [N]; ring⟩
  have kN : K∣N := ⟨R*w^2*K,by dsimp [N]; ring⟩
  let l := 3*a*s^2+2*b*s*t+c*t^2
  let m := b*s^2+2*c*s*t+3*d*t^2
  have disc := polar_discriminant a b c d s t
  obtain ⟨x,y,dx,dy,eqn,hi⟩ := growing_polar nf (disc.symm ▸ positive) (disc.symm ▸ ns)
    nz npos l m (|H|+|e|+1)
  have hx := (Int.modEq_iff_dvd.mpr dx).symm
  have hy := (Int.modEq_iff_dvd.mpr dy).symm
  have lev : polar a b c d s t x y=level := eqn
  let mid := f x y+l*x+m*y
  have plus : input W x y s t 3=mid+e := by
    rw [input,den]
    dsimp [mid,e,level,l,m,f,form,polar,quadratic] at lev ⊢
    linear_combination lev
  have minus : input W x y (-s) (-t) 3=mid-e := by
    rw [input,den]
    dsimp [mid,e,level,l,m,f,form,polar,quadratic] at lev ⊢
    linear_combination -lev
  have hu : old W s t x y ≡ old W s t u v [ZMOD N] := by
    simp only [old,input,den]
    exact (form_congr a b c d (hx.add_right s) (hy.add_right t)).mul
      (form_congr a b c d (hx.add_right (-s)) (hy.add_right (-t)))
  have all (σ : Equiv.Perm (Fin 3)) : IsCoprime (old W s t x y) (crossed W n s t x y σ 3) :=
    preserve_pair (clean σ) hu (respect N x y hx hy σ) (fun p hp h₁ h₂ => (elim x y lev σ p hp h₁ h₂).trans rN)
  have sep (r z : ℤ) (sign : polar a b c d s t r z=3*f s t)
      (p : ℕ) (xx : (p:ℤ)∣x-r) (yy : (p:ℤ)∣y-z) : (p:ℤ)∣w := by
    have congr := polar_congr a b c d s t (Int.modEq_iff_dvd.mpr xx).symm (Int.modEq_iff_dvd.mpr yy).symm
    rw [lev,sign] at congr
    exact Int.modEq_iff_dvd.mp congr.symm
  have sp (p : ℕ) (xp : (p:ℤ)∣x+s) (yp : (p:ℤ)∣y+t) : (p:ℤ)∣N := by
    apply Dvd.dvd.trans _ wN
    exact sep (-s) (-t) (by dsimp [polar,quadratic,f,form]; ring) p (by simpa using xp) (by simpa using yp)
  have sm (p : ℕ) (xp : (p:ℤ)∣x-s) (yp : (p:ℤ)∣y-t) : (p:ℤ)∣N :=
    (sep s t (by dsimp [polar,quadratic,f,form]; ring) p xp yp).trans wN
  have pair : PrimitivePair a b c d x y s t := by
    refine ⟨preserve_pair prim.1 (hx.add_right s) (hy.add_right t) (fun p _ => sp p),
      preserve_pair prim.2.1 (hx.sub_right s) (hy.sub_right t) (fun p _ => sm p),?_⟩
    apply preserve_pair prim.2.2 (form_congr a b c d (hx.add_right s) (hy.add_right t))
      (form_congr a b c d (hx.sub_right s) (hy.sub_right t))
    intro p _ pp pm
    have eq : f (x+s) (y+t)-f (x-s) (y-t)=K := by
      rw [symmetric_difference,lev]
    exact (eq ▸ dvd_sub pp pm).trans kN
  have hh := magnitudes (H:=H) (m:=mid) (e:=e) hi
  refine ⟨x,y,hx.of_dvd rN,hy.of_dvd rN,pair,lev,?_,?_,?_,all⟩
  · rw [plus]; exact hh.1
  · rw [minus]; exact hh.2.1
  · rw [plus,minus]; exact hh.2.2

theorem return_all {a b c d s t u v n : ℤ} (W : ℤ→ℤ→Point ℤ)
    (den : ∀ x y, W x y 3=form a b c d x y)
    (nf : Nonvanishing a b c d)
    (positive : 0<hessian a b c d s t) (ns : ¬IsSquare (hessian a b c d s t))
    (nz : u≠0 ∨ v≠0) (content : polar a b c d s t u v-3*form a b c d s t≠0)
    (gap : polar a b c d s t u v+form a b c d s t≠0)
    {R : ℤ} (rpos : 0<R)
    (clean : ∀ σ : Equiv.Perm (Fin 3), IsCoprime (old W s t u v) (crossed W n s t u v σ 3))
    (respect : ∀ (N x y : ℤ), x≡u [ZMOD N] → y≡v [ZMOD N] → ∀ σ : Equiv.Perm (Fin 3),
      crossed W n s t x y σ 3≡crossed W n s t u v σ 3 [ZMOD N])
    (elim : ∀ x y : ℤ, polar a b c d s t x y=polar a b c d s t u v →
      ∀ σ : Equiv.Perm (Fin 3), ∀ p : ℕ, p.Prime → (p:ℤ)∣old W s t x y →
        (p:ℤ)∣crossed W n s t x y σ 3 → (p:ℤ)∣R)
    (prim : PrimitivePair a b c d u v s t) (H : ℤ) :
    ∃ x y : ℤ, PrimitivePair a b c d x y s t ∧
      polar a b c d s t x y=polar a b c d s t u v ∧
      H < |input W x y s t 3| ∧ H < |input W x y (-s) (-t) 3| ∧
      abs (|input W x y s t 3|-|input W x y (-s) (-t) 3|)=
        2*|polar a b c d s t u v+form a b c d s t| ∧
      ∀ σ : Equiv.Perm (Fin 3), IsCoprime (old W s t x y) (crossed W n s t x y σ 3) := by
  obtain ⟨x,y,_,_,h⟩ := return_congr W den nf positive ns nz content gap rpos clean respect elim prim H
  exact ⟨x,y,h⟩

#print axioms return_congr
#print axioms return_all
#print axioms crossed_on
end ThreeCubesResearch.CubicGapCrossedReturn
