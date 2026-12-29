import Dec29FXMeshFlat

/-! Prime powers extracted from disjoint faces. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact Finset

/-- Data supplied by one small patch. -/
structure Slice (T : ℕ → Vec) (n : ℤ) (t : ℕ) (S : Finset ℕ)
    (L : Equations) extends Model L where
  q : ℕ
  m : ℕ
  qp : 0 < q
  mp : 0 < m
  point : base = T q
  div : m ∣ q
  large : t^233 ≤ m
  supp : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S
  size : ∀ i, |base i| ≤ (t:ℤ)^312
  width : ∀ v ∈ rows, ∀ i, |v i| ≤ (t:ℤ)^78
  tan : ∀ v ∈ rows, (m:ℤ) ∣ polar v base
  level : (m:ℤ) ∣ cube base - n

/-- One label occurring on many disjoint supports. -/
structure Common (T : ℕ → Vec) (n : ℤ) (t : ℕ) (S : Finset ℕ)
    (L : Equations) where
  sets : Finset (Finset ℕ)
  contained : ∀ A ∈ sets, A ⊆ S
  tiny : ∀ A ∈ sets, A.card ≤ 3
  disjoint : (sets : Set (Finset ℕ)).PairwiseDisjoint id
  many : S.card ≤ 9*sets.card
  data : ∀ A ∈ sets, Nonempty (Slice T n t A L)

variable {T : ℕ → Vec} {n d : ℤ} {S : Finset ℕ} {L : Equations}
  {p m t w b : ℕ}

/-- A prime power at one site after cancelling an integer multiplier. -/
structure Piece (m t w p : ℕ) (d : ℤ) where
  k : ℕ
  large : t^w ≤ p^k
  power : p^k ∣ m
  cancel : ∀ x : ℤ, (m:ℤ) ∣ d*x → (p:ℤ)^k ∣ x

theorem prime_piece (tp : 2 ≤ t) (mp : 0 < m) (len : S.card ≤ 3)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S)
    (dn : d ≠ 0) (db : |d| ≤ (t:ℤ)^b) (large : t^(3*w+b) < m) :
    ∃ p ∈ S, Nonempty (Piece m t w p d) := by
  let g := Nat.gcd m d.natAbs
  let u := m/g
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have gd : g ∣ d.natAbs := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gm mp
  have up : 0 < u := Nat.div_pos (Nat.le_of_dvd mp gm) gp
  have dm : u ∣ m := Nat.div_dvd_of_dvd gm
  have sub : u.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨pr,du,_⟩ := Nat.mem_primeFactors.mp hp
    exact supp p pr (du.trans dm)
  have ok : ∃ p ∈ u.primeFactors, t^w ≤ p^u.factorization p := by
    by_contra! neg
    have low : u ≤ t^(3*w) := by
      calc
        _ = ∏ p ∈ u.primeFactors, p^u.factorization p := by
          simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self up.ne').symm
        _ ≤ ∏ _p ∈ u.primeFactors, t^w :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (neg p hp).le)
        _ = t^(u.primeFactors.card*w) := by rw [prod_const,mul_comm,pow_mul]
        _ ≤ t^(3*w) := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_right _ ((card_le_card sub).trans len))
    have gb : g ≤ t^b := (Nat.le_of_dvd (Int.natAbs_pos.mpr dn) gd).trans
      (show d.natAbs ≤ t^b from by rw [←Int.natCast_natAbs] at db; exact_mod_cast db)
    apply large.not_ge
    rw [pow_add]
    exact (show m=u*g from (Nat.div_mul_cancel gm).symm).trans_le (Nat.mul_le_mul low gb)
  obtain ⟨p,hp,big⟩ := ok
  refine ⟨p,sub hp,⟨_,big,(Nat.ordProj_dvd u p).trans dm,?_⟩⟩
  intro x dx
  rw [←Nat.cast_pow,Int.natCast_dvd]
  apply (Nat.ordProj_dvd u p).trans
  apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left gp.ne').mp
  rw [Nat.mul_div_cancel' gm, ←mul_assoc,Nat.mul_div_cancel' gd]
  rw [Int.natCast_dvd,Int.natAbs_mul] at dx
  exact dx

theorem Slice.piece (u : Slice T n t S L) (tp : 2 ≤ t) (len : S.card ≤ 3)
    (dn : d ≠ 0) (db : |d| ≤ (t:ℤ)^b) (gap : 3*w+b < 233) :
    ∃ p ∈ S, Nonempty (Piece u.m t w p d) :=
  prime_piece tp u.mp len u.supp dn db ((Nat.pow_lt_pow_right tp gap).trans_le u.large)

theorem Common.choose_sites (c : Common T n t S L) (P : ℕ → Prop)
    (h : ∀ A ∈ c.sets, ∀ _u : Slice T n t A L, ∃ p ∈ A, P p) :
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = c.sets.card ∧ ∀ p ∈ U, P p := by
  classical
  have pick (A) (ha : A ∈ c.sets) : ∃ p ∈ A, P p := h A ha (c.data A ha).some
  choose! p hp ok using pick
  refine ⟨c.sets.image p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact c.contained _ ha (hp A ha)
  · apply card_image_of_injOn
    intro A ha B hb e
    exact pairwiseDisjoint_iff.mp c.disjoint ha hb
      ⟨p A,mem_inter.mpr ⟨hp A ha,e.symm ▸ hp B hb⟩⟩
  · intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact ok A ha

theorem Common.reference (c : Common T n t S L) (big : 200 ≤ S.card) :
    ∃ A, Nonempty (Slice T n t A L) := by
  have := c.many
  obtain ⟨A,h⟩ := card_pos.mp (show 0 < c.sets.card by omega)
  exact ⟨_,c.data A h⟩

#print axioms prime_piece
#print axioms Slice.piece
#print axioms Common.choose_sites

end ThreeCubesResearch.MeshSharp
