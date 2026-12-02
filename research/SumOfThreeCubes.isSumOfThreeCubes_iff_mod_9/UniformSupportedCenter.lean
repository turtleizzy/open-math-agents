import UniformSpliceCenter
import SpliceSupport

/-! A complete normalization criterion for a concrete integer chord path.
The arithmetic partition is built from the prime divisors of a single T.
The resultant integers and their prime divisors do not need to be computed. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open Polynomial CubicPath SpliceSupport
set_option maxHeartbeats 500000

theorem supported_center {n e a b : ℤ} {M g T : ℕ} (hn : n≠0) (hM : M≠0)
    (F : Point ℤ[X]) (X Y : Point ℤ) (ha : a≠0) (hb : b≠0) (hg : g=1 ∨ g=3)
    (hF : ∀ t, On n (atParam F t)) (h0 : ∀ i, (F i).eval 0=a*X i)
    (h1 : ∀ i, (F i).eval 1=b*Y i) (hD : (F 3).eval 0≠(F 3).eval 1)
    (s0 : X 0≠0) (s01 : X 0^2≠X 1^2) (s02 : X 0^2≠X 2^2) (s12 : X 1^2≠X 2^2)
    (geom : ∀ i : Fin 3, IsCoprime ((F 3).map (Int.castRingHom ℚ))
      ((F i.castSucc).map (Int.castRingHom ℚ)))
    (sa : ∀ p : ℕ, p.Prime → (p:ℤ)∣a → ¬p∣T) (sb : ∀ p : ℕ, p.Prime → (p:ℤ)∣b → p∣T)
    (xd : ∀ p : ℕ, p.Prime → ¬p∣T → ¬(p:ℤ)∣X 3)
    (yd : ∀ p : ℕ, p.Prime → p∣T → ¬(p:ℤ)∣Y 3)
    (prx : ∀ p : ℕ, p.Prime → (p:ℤ)∣n → ¬p∣T → ∃ i : Fin 3, ¬(p:ℤ)∣X i.castSucc)
    (pry : ∀ p : ℕ, p.Prime → (p:ℤ)∣n → p∣T → ∃ i : Fin 3, ¬(p:ℤ)∣Y i.castSucc)
    (lx : ∀ p : ℕ, p.Prime → p∣6*M → ¬p∣T → Admits n X g (b*e) (if p=3 then g*9 else p))
    (ly : ∀ p : ℕ, p.Prime → p∣6*M → p∣T → Admits n Y g (a*e) (if p=3 then g*9 else p)) :
    HasLocalCenter n M e := by
  classical
  have nD : F 3≠0 := fun z => hD (by simp [z])
  let R (i : Fin 3) : ℤ := Classical.choose (common_bound (F 3) (F i.castSucc) nD (geom i))
  have spec (i : Fin 3) : R i≠0 ∧ ∀ p t : ℤ, p∣(F 3).eval t → p∣(F i.castSucc).eval t → p∣R i :=
    Classical.choose_spec (common_bound (F 3) (F i.castSucc) nD (geom i))
  let H := ∏ i : Fin 3,(R i).natAbs
  let J := (27*(6*M))*n.natAbs*H
  have nH : H≠0 := Finset.prod_ne_zero_iff.2 fun i _ => Int.natAbs_ne_zero.mpr ((spec i).1)
  have nJ : J≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero (by decide) hM)) (Int.natAbs_ne_zero.mpr hn)) nH
  obtain ⟨m,k,he,mt,kt⟩ := split J T nJ
  have m0 : m≠0 := fun z => nJ (he.trans (by rw [z,zero_mul]))
  have k0 : k≠0 := fun z => nJ (he.trans (by rw [z,mul_zero]))
  have mT (p : ℕ) (hp : p.Prime) (d : p∣m) : ¬p∣T :=
    hp.coprime_iff_not_dvd.1 (mt.coprime_dvd_left d)
  have sel (p : ℕ) (hp : p.Prime) (h : p∣J) :
      (p∣T → p∣k) ∧ (¬p∣T → p∣m) := by
    rw [he] at h
    constructor
    · exact fun hT => (hp.dvd_mul.1 h).resolve_left (fun d => mT p hp d hT)
    · exact fun hT => (hp.dvd_mul.1 h).resolve_right (fun d => hT (kt p hp d))
  have pR (i : Fin 3) : (R i).natAbs ∣ J := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
    (fun j : Fin 3 => (R j).natAbs) (Finset.mem_univ i)) _
  have nJ' : n.natAbs∣J := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have mJ : 6*M∣J := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have aJ : 27∣J := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have pr (p : ℕ) (hp : p.Prime) : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have hcop : IsCoprime (a*(m:ℤ)) (b*(k:ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp d f
    have left := (pr p hp).dvd_mul.1 (Int.natCast_dvd.2 d)
    have right := (pr p hp).dvd_mul.1 (Int.natCast_dvd.2 f)
    have non : ¬p∣T := left.elim (sa p hp) (fun dv => mT p hp (by exact_mod_cast dv))
    exact non (right.elim (sb p hp) (fun dv => kt p hp (by exact_mod_cast dv)))
  apply center_of_splice F X Y ha hb (by exact_mod_cast m0) (by exact_mod_cast k0) hcop hg
    hF h0 h1 hD s0 s01 s02 s12
  · intro p hp t i x d
    have inJ := (Int.natCast_dvd.1 ((spec i).2 p t d x)).trans (pR i)
    rw [he] at inJ
    exact (hp.dvd_mul.1 inJ).imp (fun z => by exact_mod_cast z) (fun z => by exact_mod_cast z)
  · intro p hp d i z
    exact xd p hp (mT p hp (by exact_mod_cast d)) z.2
  · intro p hp d i z
    exact yd p hp (kt p hp (by exact_mod_cast d)) z.2
  · intro p hp dn
    have inJ := (Int.natCast_dvd.1 dn).trans nJ'
    by_cases hT : p∣T
    · exact Or.inr ⟨by exact_mod_cast (sel p hp inJ).1 hT,pry p hp dn hT⟩
    · exact Or.inl ⟨by exact_mod_cast (sel p hp inJ).2 hT,prx p hp dn hT⟩
  · intro p hp d
    let l := if p=3 then g*9 else p
    have L : ∃ z : ℕ, l=p^z := by
      by_cases eq : p=3
      · subst p; rcases hg with rfl|rfl
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      · exact ⟨1,by simp [l,eq]⟩
    have LJ : l∣J := by
      by_cases eq : p=3
      · subst p
        exact (show (if 3=3 then g*9 else 3)∣27 by rcases hg with rfl|rfl <;> decide).trans aJ
      · simpa [l,eq] using d.trans mJ
    obtain ⟨z,Lz⟩ := L
    rw [he] at LJ
    by_cases hT : p∣T
    · right
      have cm : p.Coprime m := hp.coprime_iff_not_dvd.2 (fun x => mT p hp x hT)
      have dk : l∣k := (Lz.symm ▸ cm.pow_left z).dvd_of_dvd_mul_left LJ
      exact ⟨by exact_mod_cast dk,yd p hp hT,ly p hp d hT⟩
    · left
      have ck : p.Coprime k := hp.coprime_iff_not_dvd.2 (fun x => hT (kt p hp x))
      have dm : l∣m := (Lz.symm ▸ ck.pow_left z).dvd_of_dvd_mul_right LJ
      exact ⟨by exact_mod_cast dm,xd p hp hT,lx p hp d hT⟩

#print axioms supported_center
end ThreeCubesResearch.UniformPrimeProgressions
