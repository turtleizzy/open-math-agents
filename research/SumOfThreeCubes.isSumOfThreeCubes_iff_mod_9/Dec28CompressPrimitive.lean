import Dec28CompressCancel
import Dec27MxPatch

/-! No common divisor at marked or unmarked primes. -/
namespace ThreeCubesResearch.Compress

open GUCone.Approx

variable {m a b j c n : ℤ} {p : ℕ}

def Primitive (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣x → (p:ℤ)∣y → (p:ℤ)∣z → False

theorem common_square {x y z r : ℤ} (hx : r∣x) (hy : r∣y) (hz : r∣z) :
    r^2∣x^3+y^3+z^3 := by
  have f {t : ℤ} (h : r∣t) : r^2∣t^3 :=
    dvd_trans (pow_dvd_pow _ (by decide : 2≤3)) (pow_dvd_pow_of_dvd h 3)
  exact dvd_add (dvd_add (f hx) (f hy)) (f hz)

theorem no_common (h : Prime (p:ℤ)) (hn : ¬(p:ℤ)∣2)
    (dx : (p:ℤ)∣D a b j-c) (dy : (p:ℤ)∣ -D a b j-c) :
    (p:ℤ)∣D a b j ∧ (p:ℤ)∣c := by
  have t : (p:ℤ)∣2*D a b j := by
    rw [show 2*D a b j=(D a b j-c)-(-D a b j-c) by ring]
    exact dvd_sub dx dy
  have d := (h.dvd_or_dvd t).resolve_left hn
  exact ⟨d,by simpa using dvd_sub d dx⟩

theorem Pin.away (u : Pin p a b j) (hp : p.Prime) (he : 6*c=A a b j)
    (dx : (p:ℤ)∣D a b j-c) (dy : (p:ℤ)∣ -D a b j-c) : False := by
  have h := Nat.prime_iff_prime_int.mp hp
  apply u.1
  rw [←input_dvd h]
  by_cases ep : p=2
  · have d : 4∣6*c := he.symm ▸ show (4:ℤ)∣A a b j from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (u.2 ep) _) _
    subst p
    norm_num at dx ⊢
    omega
  have ne : ¬(p:ℤ)∣2 := fun d => ep
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast d))
  exact (no_common h ne dx dy).1

theorem Row.primitive (h : Row n m a b j) (hm : 2∣m)
    (hs : ∀ q : ℕ, q.Prime → (q:ℤ)∣m → (q:ℤ)^2∣m)
    (cl : Clean (m^2) a b) (he : 6*c=A a b j) (e : value a b j c ≡ n [ZMOD m]) :
    Primitive (D a b j-c) (-D a b j-c) (z a b j) := by
  intro q hq dx dy dz
  by_cases dp : (q:ℤ)∣m
  · have u := common_square dx dy dz
    rw [←three he] at u
    have f : (q:ℤ)^2∣n := by
      simpa using dvd_add u (e.of_dvd (hs q hq dp)).dvd
    exact (h.pin q hq dp f).away hq he dx dy
  have pr := Nat.prime_iff_prime_int.mp hq
  have ne : ¬(q:ℤ)∣2 := fun d => dp (dvd_trans d hm)
  obtain ⟨t,r⟩ := no_common pr ne dx dy
  obtain ⟨r,s⟩ := unmarked pr ne he t r dz
  exact pr.not_isUnit (cl _ (pr.coprime_iff_not_dvd.mpr dp).symm.pow_left r s)

#print axioms Row.primitive

end ThreeCubesResearch.Compress
