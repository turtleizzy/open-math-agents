import Dec30SCritWeak

/-! A line label independent of the vertex. It detects both sorts of
changes to a prime exponent without choosing primitive representatives. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh Finset

variable {P x u v : Vec} {q m D a b : ℤ} {L : ℤ → Vec → Prop}
  {s t : Finset ℕ} {p : ℕ}

/-- Only the usual subgroup and divisibility conditions are needed. -/
structure System (L : ℤ → Vec → Prop) : Prop where
  stable : ∀ m, Stable (L m)
  scale : ∀ {m x}, L m x → ∀ c : ℤ, L m (c • x)
  down : ∀ {m a x}, L (m*a) x → L m x
  up : ∀ {m x}, L m x → ∀ a : ℤ, L (m*a) (a • x)

theorem ray_system (P : Vec) : System (Ray P) := by
  refine ⟨ray_stable P,?_,fun h => h.down,fun h a => h.up a⟩
  rintro m _ ⟨a,w,rfl⟩ c
  exact ⟨c*a,c • w,by rw [smul_add,smul_smul,smul_smul,smul_smul,mul_comm c m]⟩

theorem tan_system (P : Vec) : System (Tan P) := by
  refine ⟨tan_stable P,?_,fun h => h.down,fun h a => h.up a⟩
  intro m x h c
  unfold Tan at *
  rw [dot_sc]
  exact dvd_mul_of_dvd_right h c

theorem System.bezout (sys : System L) (co : IsCoprime a b)
    (ha : L m (a • x)) (hb : L m (b • x)) : L m x := by
  obtain ⟨s,t,h⟩ := co
  have e := sys.stable m _ _ (sys.scale ha s) hb t
  rw [smul_smul,smul_smul,← add_smul,h,one_smul] at e
  exact e

theorem System.merge (sys : System L) (co : IsCoprime a b)
    (ha : L (m*a) x) (hb : L (m*b) x) : L (m*(a*b)) x := by
  apply sys.bezout co
  · rw [mul_comm a b,← mul_assoc]
    exact sys.up hb a
  · rw [← mul_assoc]
    exact sys.up ha b

/-- A bit matches the rational line through u when increasing its
exponent preserves all previously admitted points on the line. -/
def Match (L : ℤ → Vec → Prop) (m : ℤ) (u : Vec) (p : ℕ) : Prop :=
  ∀ v, cross u v = 0 → L m v → L (m*p) v

theorem flip_cross (h : cross u v = 0) : cross v u = 0 := by
  rw [show cross v u = -cross u v by
    ext i; fin_cases i <;> simp [cross] <;> ring, h,neg_zero]

theorem cross_trans (nv : v ≠ 0) (h : cross u v = 0) (k : cross v x = 0) :
    cross u x = 0 := by
  obtain ⟨i,z⟩ := exists_coord nv
  have cu : (v i) • u = (u i) • v := by
    ext j; exact (cross_coord (flip_cross h) i j).trans (mul_comm _ _)
  have e : (v i) • cross u x = (u i) • cross v x := by
    calc
      _ = cross (v i • u) x := by ext j; fin_cases j <;> simp [cross] <;> ring
      _ = _ := by rw [cu]; ext j; fin_cases j <;> simp [cross] <;> ring
  rw [k,smul_zero] at e
  exact (smul_eq_zero.mp e).resolve_left z

theorem match_iff (nu : u ≠ 0) (nv : v ≠ 0) (h : cross u v = 0) :
    Match L m u p ↔ Match L m v p :=
  ⟨fun a x b => a x (cross_trans nv h b),
   fun a x b => a x (cross_trans nu (flip_cross h) b)⟩

theorem System.miss (sys : System L) (prime : p.Prime) (e : ¬ Match L m u p)
    (h : L (m*p) u) (i : Fin 3) : (p:ℤ) ∣ u i := by
  by_contra nei
  have co : IsCoprime (p:ℤ) (u i) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      prime.coprime_iff_not_dvd,← Int.natCast_dvd]
    exact nei
  apply e
  intro v z a
  apply sys.bezout co (sys.up a _)
  rw [show u i • v = v i • u by ext j; exact (cross_coord z i j).trans (mul_comm _ _)]
  exact sys.scale h _

def mult (s : Finset ℕ) : ℤ := ∏ p ∈ s, (p:ℤ)

def Primes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

theorem Primes.pos (h : Primes s) : 0 < mult s :=
  Finset.prod_pos fun p hp => Int.natCast_pos.mpr (h p hp).pos

theorem Primes.sub (h : Primes s) (e : t ⊆ s) : Primes t :=
  fun p hp => h p (e hp)

theorem Primes.coprime (hs : Primes s) (ht : Primes t) (d : Disjoint s t) :
    IsCoprime (mult s) (mult t) := by
  refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun r hr => ?_
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.coprime_primes (hs p hp) (ht r hr)).mpr
    (fun e => (Finset.disjoint_left.mp d hp) (e.symm ▸ hr))

theorem System.all_hit_aux (sys : System L) (hs : Primes s) (h : L m u)
    (hit : ∀ p ∈ s, Match L m u p) : L (m*mult s) u := by
  induction s using Finset.induction_on with
  | empty => simpa [mult] using h
  | @insert p s np ih =>
    have t : Primes s := hs.sub (subset_insert p s)
    have e : IsCoprime (p:ℤ) (mult s) := by
      refine IsCoprime.prod_right fun r hr => ?_
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes (hs p (mem_insert_self _ _)) (t r hr)).mpr
        (fun eq => np (eq.symm ▸ hr))
    rw [show mult (insert p s) = p*mult s from Finset.prod_insert np]
    exact sys.merge e (hit p (mem_insert_self _ _) u
      (by ext i; fin_cases i <;> simp [cross] <;> ring) h)
      (ih t (fun r hr => hit r (mem_insert_of_mem hr)))

theorem System.all_hit (sys : System L) (hs : Primes s) (co : IsCoprime a (mult s))
    (h : L (m*a) u) (hit : ∀ p ∈ s, Match L m u p) :
    L ((m*a)*mult s) u := by
  rw [mul_assoc]
  exact sys.merge co h (sys.all_hit_aux hs (sys.down h) hit)

theorem System.all_miss (sys : System L) (hs : Primes s)
    (h : L ((m*a)*mult s) u) (miss : ∀ p ∈ s, ¬ Match L m u p) :
    ∃ v, u = mult s • v := by
  have each (i : Fin 3) : mult s ∣ u i := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp r hr ne
      change IsCoprime (p:ℤ) (r:ℤ)
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.coprime_primes (hs p hp) (hs r hr)).mpr ne
    intro p hp
    apply sys.miss (hs p hp) (miss p hp) _ i
    obtain ⟨b,eq⟩ := Finset.dvd_prod_of_mem (fun p : ℕ => (p:ℤ)) hp
    change mult s = p*b at eq
    rw [eq,show m*a*((p:ℤ)*b) = m*p*(a*b) by ring] at h
    exact sys.down h
  choose v e using each
  exact ⟨v,funext e⟩

#print axioms ray_system
#print axioms tan_system
#print axioms match_iff
#print axioms System.miss
#print axioms System.all_hit
#print axioms System.all_miss

end ThreeCubesResearch.SCrit
