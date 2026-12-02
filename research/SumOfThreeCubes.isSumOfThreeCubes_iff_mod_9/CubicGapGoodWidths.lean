import CubicGapBoundaryBasis

/-! A single exceptional polynomial for parallel lines of midpoints, and
primitivity recovered from the exact removal of old prime factors. -/
namespace ThreeCubesResearch.CubicGapGoodWidths
open CubicPath CubicGapCrossedGeometry CubicGapIntegralElimination CubicGapBoundaryRays
open CubicGapBoundaryBasis Polynomial Finset

def width {R : Type*} [CommRing R] (s t u v : ℤ) (x y : R) : R := t*(x-u)-s*(y-v)

@[simp] theorem map_width {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s t u v : ℤ) (x y : R) : f (width s t u v x y)=width s t u v (f x) (f y) := by simp [width]

theorem on_line (s t u v j k : ℤ) :
    width s t u v (u+j*t+k*s) (v-j*s+k*t)=(s^2+t^2)*j := by dsimp [width]; ring

theorem eliminate_widths (F : Coefficients) (n s t u v : ℤ) (top : F 0 3≠0)
    (finite : ∀ (L : Type) [Field L] [CharZero L] (α : L), chart F α 1 3=0 →
      ∀ σ : Perm, ray F n s t s t σ α≠0 ∧ ray F n s t (-s) (-t) σ α≠0) :
    ∃ B : ℤ[X], B≠0 ∧ ∀ j k p : ℤ, ∀ σ : Perm,
      let x := u+j*t+k*s
      let y := v-j*s+k*t
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣B.eval ((s^2+t^2)*j) := by
  let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have each (σ : Perm) := exceptional_levels (inputs F s t X Y) (output F n s t X Y σ) (width s t u v X Y)
    (by
      intro K _ _ f old new
      obtain ⟨hx,hy⟩ := coordinates_from_rays F n s t top finite K (f X) (f Y) σ
        (by simpa only [map_inputs] using old) (by simpa only [map_output] using new)
      let L := algebraicClosure ℚ K
      let xx : L := ⟨f X,hx⟩
      let yy : L := ⟨f Y,hy⟩
      have he := map_width (algebraMap L K) s t u v xx yy
      have hm : width s t u v (f X) (f Y)∈L := he ▸ (width s t u v xx yy).property
      rw [map_width]
      exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (mem_algebraicClosure_iff.mp hm))
  choose B bn bound using each
  refine ⟨∏ σ, B σ,prod_ne_zero_iff.mpr (by simpa using bn),?_⟩
  intro j k p σ x y po pn
  let e := MvPolynomial.eval ![x,y]
  have ex : e X=x := by simp [e,X]
  have ey : e Y=y := by simp [e,Y]
  have dv := bound σ e p (by simpa [ex,ey] using po) (by simpa [ex,ey] using pn)
  rw [Polynomial.eval_prod]
  apply Dvd.dvd.trans _ (dvd_prod_of_mem (fun i => (B i).eval ((s^2+t^2)*j)) (mem_univ σ))
  simpa only [map_width,ex,ey,x,y,on_line] using dv

private theorem flag_primitive (x y : ℤ) (h : ∀ (p : ℕ), p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → False) :
    IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  exact Nat.coprime_of_dvd (fun p hp a b => h p hp (Int.natCast_dvd.mpr a) (Int.natCast_dvd.mpr b))

/-- Exact coprimality against just the identity-order chord already forces
the old/old coprimality and the primitivity of both parameter pairs. -/
theorem original_primitive (F : Coefficients) (n s t x y : ℤ)
    (clean : IsCoprime (inputs F s t x y) (output F n s t x y 1)) :
    CubicGapReturn.PrimitivePair (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y s t := by
  have both {p : ℕ} (hp : p.Prime) (ho : (inputs F s t (x:ZMod p) (y:ZMod p))=0)
      (hn : (output F n s t (x:ZMod p) (y:ZMod p) 1)=0) : False := by
    let : Fact p.Prime := ⟨hp⟩
    have H := clean.map (Int.castRingHom (ZMod p))
    rw [map_inputs,map_output] at H
    change IsCoprime (inputs F s t (x:ZMod p) (y:ZMod p)) (output F n s t (x:ZMod p) (y:ZMod p) 1) at H
    rw [ho,hn] at H; simpa using H
  constructor
  · apply flag_primitive
    intro p hp i j
    have a : (x:ZMod p)+s=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr i
    have b : (y:ZMod p)+t=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr j
    apply both hp <;> simp [inputs,output,a,b,chart,TangentPencil.atBinary,chord,mix]
  constructor
  · apply flag_primitive
    intro p hp i j
    have a : (x:ZMod p)-s=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr i
    have b : (y:ZMod p)-t=0 := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr j
    have z (i : Fin 4) : chart F ((x:ZMod p)-s) ((y:ZMod p)-t) i=0 := by simp [a,b,chart,TangentPencil.atBinary]
    have zp : CubicGapCrossedReturn.permute (1:Perm) (chart F ((x:ZMod p)-s) ((y:ZMod p)-t))=0 := by
      have hh : chart F ((x:ZMod p)-s) ((y:ZMod p)-t)=0 := funext z
      rw [hh]
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · change CubicGapCrossedReturn.permute (1:Perm) (0 : Point (ZMod p)) 3=0; simp
      · simp
    apply both hp
    · simp [inputs,z]
    · simp [output,chord,mix,zp,z]
  · apply flag_primitive
    intro p hp i j
    have convertForm (u v : ℤ) :
        (Int.castRingHom (ZMod p)) (PrimeDenominatorForms.form (F 0 3) (F 1 3) (F 2 3) (F 3 3) u v)=
          chart F (u:ZMod p) (v:ZMod p) 3 := by simp [chart,TangentPencil.atBinary,PrimeDenominatorForms.form]
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr i
    have b := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr j
    change (Int.castRingHom (ZMod p)) _=0 at a b
    rw [convertForm] at a b
    push_cast at a b
    apply both hp <;> simp [inputs,output,chord,a,b]

#print axioms eliminate_widths
#print axioms original_primitive
end ThreeCubesResearch.CubicGapGoodWidths
