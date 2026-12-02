import CubicGapOrbit

/-! Coprime primitive parameter pairs recur along a polar conic. Their two
cubic values have a fixed gap, including after taking absolute values. -/
namespace ThreeCubesResearch.CubicGapReturn

open CubicGapDirections CubicGapPell CubicGapOrbit PrimeDenominatorForms

def PrimitivePair (a b c d u v s t : ℤ) : Prop :=
  IsCoprime (u+s) (v+t) ∧ IsCoprime (u-s) (v-t) ∧
    IsCoprime (form a b c d (u+s) (v+t)) (form a b c d (u-s) (v-t))

theorem form_congr {N x y u v : ℤ} (a b c d : ℤ)
    (hx : x ≡ u [ZMOD N]) (hy : y ≡ v [ZMOD N]) :
    form a b c d x y ≡ form a b c d u v [ZMOD N] := by
  unfold form
  gcongr

theorem polar_congr {N x y u v : ℤ} (a b c d s t : ℤ)
    (hx : x ≡ u [ZMOD N]) (hy : y ≡ v [ZMOD N]) :
    polar a b c d s t x y ≡ polar a b c d s t u v [ZMOD N] := by
  unfold polar quadratic
  gcongr

/-- Preserve a coprime pair when every new common prime divides the modulus
on which both residues are fixed. -/
theorem preserve_pair {M x y u v : ℤ} (old : IsCoprime u v)
    (hx : x ≡ u [ZMOD M]) (hy : y ≡ v [ZMOD M])
    (bound : ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣M) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp px py
  have h1 := Int.natCast_dvd.mpr px
  have h2 := Int.natCast_dvd.mpr py
  have pm := bound p hp h1 h2
  have ou := Int.modEq_zero_iff_dvd.mp ((hx.of_dvd pm).symm.trans (Int.modEq_zero_iff_dvd.mpr h1))
  have ov := Int.modEq_zero_iff_dvd.mp ((hy.of_dvd pm).symm.trans (Int.modEq_zero_iff_dvd.mpr h2))
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p:ℤ)).not_isUnit
    (old.isUnit_of_dvd' ou ov)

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

theorem recur {a b c d u v s t : ℤ} (nf : Nonvanishing a b c d)
    (positive : 0<hessian a b c d s t) (ns : ¬IsSquare (hessian a b c d s t))
    (nz : u≠0 ∨ v≠0) (old : PrimitivePair a b c d u v s t)
    (content : polar a b c d s t u v-3*form a b c d s t≠0)
    (gap : polar a b c d s t u v+form a b c d s t≠0) {M : ℤ} (hM : 0<M) (H : ℤ) :
    ∃ x y : ℤ, x ≡ u [ZMOD M] ∧ y ≡ v [ZMOD M] ∧ PrimitivePair a b c d x y s t ∧
      H < |form a b c d (x+s) (y+t)| ∧ H < |form a b c d (x-s) (y-t)| ∧
      abs (|form a b c d (x+s) (y+t)|-|form a b c d (x-s) (y-t)|) =
        2*|polar a b c d s t u v+form a b c d s t| := by
  let f := form a b c d
  let P := polar a b c d s t u v
  let W := P-3*f s t
  let E := P+f s t
  let K := 2*E
  let N := M*W^2*K^2
  have wn : W≠0 := content
  have kn : K≠0 := mul_ne_zero (by decide) gap
  have npos : 0<N := mul_pos (mul_pos hM (sq_pos_of_ne_zero wn)) (sq_pos_of_ne_zero kn)
  have mN : M∣N := ⟨W^2*K^2,by dsimp [N]; ring⟩
  have wN : W∣N := ⟨M*W*K^2,by dsimp [N]; ring⟩
  have kN : K∣N := ⟨M*W^2*K,by dsimp [N]; ring⟩
  let l := 3*a*s^2+2*b*s*t+c*t^2
  let m := b*s^2+2*c*s*t+3*d*t^2
  have disc := polar_discriminant a b c d s t
  obtain ⟨x,y,dx,dy,eqn,hi⟩ := growing_polar nf (disc.symm ▸ positive) (disc.symm ▸ ns)
    nz npos l m (|H|+|E|+1)
  have hP : polar a b c d s t x y=P := eqn
  have rx : x ≡ u [ZMOD N] := (Int.modEq_iff_dvd.mpr dx).symm
  have ry : y ≡ v [ZMOD N] := (Int.modEq_iff_dvd.mpr dy).symm
  let mean := f x y+l*x+m*y
  have hp : f (x+s) (y+t)=mean+E := by
    dsimp only [mean,E,P,f,l,m,form,polar,quadratic] at hP ⊢
    linear_combination hP
  have hm : f (x-s) (y-t)=mean-E := by
    dsimp only [mean,E,P,f,l,m,form,polar,quadratic] at hP ⊢
    linear_combination -hP
  have bounds := magnitudes (H:=H) (m:=mean) (e:=E) hi
  rw [←hp,←hm] at bounds
  refine ⟨x,y,rx.of_dvd mN,ry.of_dvd mN,?_,bounds⟩
  obtain ⟨op,om,oc⟩ := old
  have hplus (p : ℕ) (pu : (p:ℤ) ∣ x+s) (pv : (p:ℤ) ∣ y+t) : (p:ℤ)∣W := by
    have a₁ : x ≡ -s [ZMOD (p:ℤ)] := (Int.modEq_iff_dvd.mpr (by simpa using pu : (p:ℤ)∣x-(-s))).symm
    have a₂ : y ≡ -t [ZMOD (p:ℤ)] := (Int.modEq_iff_dvd.mpr (by simpa using pv : (p:ℤ)∣y-(-t))).symm
    have q := polar_congr a b c d s t a₁ a₂
    have ev : polar a b c d s t (-s) (-t)=3*f s t := by dsimp [polar,quadratic,f,form]; ring
    rw [hP,ev] at q
    exact Int.modEq_iff_dvd.mp q.symm
  have hminus (p : ℕ) (pu : (p:ℤ) ∣ x-s) (pv : (p:ℤ) ∣ y-t) : (p:ℤ)∣W := by
    have q := polar_congr a b c d s t (Int.modEq_iff_dvd.mpr pu).symm (Int.modEq_iff_dvd.mpr pv).symm
    have ev : polar a b c d s t s t=3*f s t := by dsimp [polar,quadratic,f,form]; ring
    rw [hP,ev] at q
    exact Int.modEq_iff_dvd.mp q.symm
  have xp := rx.add_right s
  have yp := ry.add_right t
  have xm := rx.sub_right s
  have ym := ry.sub_right t
  refine ⟨preserve_pair op xp yp (fun p _ hx hy => (hplus p hx hy).trans wN),
    preserve_pair om xm ym (fun p _ hx hy => (hminus p hx hy).trans wN),?_⟩
  apply preserve_pair oc (form_congr a b c d xp yp) (form_congr a b c d xm ym)
  intro p _ p₁ p₂
  have ke : f (x+s) (y+t)-f (x-s) (y-t)=K := by rw [hp,hm]; dsimp [K]; ring
  exact (ke ▸ dvd_sub p₁ p₂).trans kN

#print axioms recur
end ThreeCubesResearch.CubicGapReturn
