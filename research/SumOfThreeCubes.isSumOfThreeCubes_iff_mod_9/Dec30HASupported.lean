import Dec30HAValues

/-! Forcing extra prime factors in the denominator of the normalized interpolation used by UniformSupportedCenter. -/
namespace ThreeCubesResearch.HA

open Finset Stride
open scoped Classical
set_option maxHeartbeats 300000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Polynomial PrescribedSplice CubicPath SpliceSupport

def Rich (D : ℤ) (L : ℕ) := ∃ S : Finset ℕ, S.card = L ∧ ∀ p ∈ S,p.Prime ∧ p ∣ D.natAbs

def RichCenter (n : ℤ) (M L : ℕ) := ∃ Q : Point ℤ, On n Q ∧ Q 3 ≠ 0 ∧
    IsCoprime (M:ℤ) (Q 3) ∧ (∀ i : Fin 3, IsCoprime (Q 3) (Q i.castSucc)) ∧ Rich (Q 3) L

theorem rich_supported {a b : ℤ} {M T : ℕ} (hM : M≠0)
    (F : Point ℤ[X]) (X Y : Point ℤ) (ha : a≠0) (hb : b≠0)
    (hF : ∀ t, On n (atParam F t)) (h0 : ∀ i, (F i).eval 0=a*X i)
    (h1 : ∀ i, (F i).eval 1=b*Y i) (hD : (F 3).eval 0≠(F 3).eval 1)
    (geom : ∀ i : Fin 3, IsCoprime ((F 3).map (Int.castRingHom ℚ))
      ((F i.castSucc).map (Int.castRingHom ℚ)))
    (sa : ∀ p : ℕ, p.Prime → (p:ℤ)∣a → ¬p∣T) (sb : ∀ p : ℕ, p.Prime → (p:ℤ)∣b → p∣T)
    (xd : ∀ p : ℕ, p.Prime → ¬p∣T → ¬(p:ℤ)∣X 3)
    (yd : ∀ p : ℕ, p.Prime → p∣T → ¬(p:ℤ)∣Y 3) (L : ℕ) :
    RichCenter n M L := by
  have nD : F 3 ≠ 0 := fun z => hD (by simp [z])
  choose R nz spec using fun i : Fin 3 => common_bound (F 3) (F i.castSucc) nD (geom i)
  let J := M * ∏ i : Fin 3,(R i).natAbs
  have nJ : J ≠ 0 := mul_ne_zero hM (prod_ne_zero_iff.mpr
    fun i _ => Int.natAbs_ne_zero.mpr (nz i))
  obtain ⟨m,k,he,mt,kt⟩ := SpliceSupport.split J T nJ
  have m0 : m ≠ 0 := fun z => nJ (he.trans (by rw [z,zero_mul]))
  have k0 : k ≠ 0 := fun z => nJ (he.trans (by rw [z,mul_zero]))
  have mT (p : ℕ) (hp : p.Prime) (d : p ∣ m) : ¬p ∣ T :=
    hp.coprime_iff_not_dvd.mp (mt.coprime_dvd_left d)
  have pr (p : ℕ) (hp : p.Prime) : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hcop : IsCoprime (a*(m:ℤ)) (b*(k:ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp d f
    have left := (pr p hp).dvd_mul.mp (Int.natCast_dvd.mpr d)
    have right := (pr p hp).dvd_mul.mp (Int.natCast_dvd.mpr f)
    have u := left.elim (sa p hp) (fun dv => mT p hp (by exact_mod_cast dv))
    exact u (right.elim (sb p hp) (fun dv => kt p hp (by exact_mod_cast dv)))
  have bad (p : ℕ) (hp : p.Prime) (t : ℤ) (i : Fin 3)
      (x : (p:ℤ)∣(F i.castSucc).eval t) (d : (p:ℤ)∣(F 3).eval t) :
      (p:ℤ)∣(m:ℤ) ∨ (p:ℤ)∣(k:ℤ) := by
    have s : (R i).natAbs ∣ J := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) _
    have v := (Int.natCast_dvd.mp (spec i p t d x)).trans s
    rw [he] at v
    exact (hp.dvd_mul.mp v).imp (fun z => by exact_mod_cast z) (fun z => by exact_mod_cast z)
  obtain ⟨u,all⟩ := exact_content F X Y a b m k ha hb hcop h0 h1 bad
    (fun p hp d _ e => xd p hp (mT p hp (by exact_mod_cast d)) e.2)
    (fun p hp d _ e => yd p hp (kt p hp (by exact_mod_cast d)) e.2)
  have ab := mul_ne_zero ha hb
  obtain ⟨v,S,c,w,y⟩ := many_values (F 3) hD ((a*m)*(b*k)) u (a*b)
    (mul_ne_zero (mul_ne_zero ha (by exact_mod_cast m0)) (mul_ne_zero hb (by exact_mod_cast k0))) ab L
  obtain ⟨Q,eq,qx,qy,cop⟩ := all v
  let t := u+v*((a*m)*(b*k))
  have f (i : Fin 4) : (F i).eval t=a*b*Q i := by simpa only [t,mul_assoc] using eq i
  have j : On n Q := by
    have s := hF t
    simp only [On,atParam,f,mul_pow] at s
    apply mul_left_cancel₀ (pow_ne_zero 3 ab)
    linear_combination s
  refine ⟨Q,j,fun z => w (by rw [f 3,z,mul_zero]),?_,fun i => (cop i).symm,S,c,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp d e
    have l := Int.natCast_dvd.mpr e
    have r : p ∣ J := d.trans (dvd_mul_right ..)
    rw [he] at r
    rcases hp.dvd_mul.mp r with b | b
    · exact xd p hp (mT p hp b) (((qx _).of_dvd
        (Int.natCast_dvd_natCast.mpr b)).dvd_iff.mp (dvd_mul_of_dvd_right l _))
    exact yd p hp (kt p hp b) (((qy _).of_dvd
      (Int.natCast_dvd_natCast.mpr b)).dvd_iff.mp (dvd_mul_of_dvd_right l _))
  intro p d
  obtain ⟨hp,g,h⟩ := y p d
  rw [f 3] at g
  exact ⟨hp,Int.natCast_dvd.mp (((pr p hp).dvd_mul.mp g).resolve_left h)⟩

#print axioms rich_supported

end
end ThreeCubesResearch.HA
