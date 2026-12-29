import Dec29FXMeshEstimates

/-! Edge data on the two-prime-factor multiplicative walks. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact

def Mix (S : Finset ℕ) (L : ℕ) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ i j : ℕ, L = p^i * q^j

def Step (T : ℕ → Vec) (S : Finset ℕ) (B H M : ℕ) (v : Vec) : Prop :=
  ∃ L m : ℕ, Mix S L ∧ Band (B*H^3) M L ∧ 0 < m ∧ m ≤ M ∧
    T (B*(m*L)) = T (B*L) + ((B*L : ℕ) : ℤ) • v

structure Centre (T : ℕ → Vec) (S : Finset ℕ) (n D : ℤ) (A : Vec) : Prop where
  value : cube A = n * D ^ 3
  pos : 0 < D
  minimal : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D → ∃ i, ¬ (p : ℤ) ∣ A i
  matchAt : ∀ p ∈ S, AtPrime T p D A

structure Normal (A : Vec) (g : ℤ) (N U : Vec) (H : ℕ) : Prop where
  data : Square A = g • N
  unit : dot U N = 1
  bound : ∀ j, |N j| ≤ (H : ℤ)
  sharp : ∃ j, |N j| = (H : ℤ)

variable {T : ℕ → Vec} {S : Finset ℕ} {A v w N U : Vec}
  {M B H J L q p : ℕ} {n D g C : ℤ}

theorem getNormal (ne : A ≠ 0) : ∃ (g : ℤ) (N U : Vec) (H : ℕ),
    Normal A g N U H := by
  have n2 : Square A ≠ 0 := by
    obtain ⟨i,hi⟩ := exists_coord ne
    intro eq
    exact (pow_ne_zero 2 hi) (congrFun eq i)
  obtain ⟨g,N,U,_,d,u⟩ := primitive n2
  obtain ⟨j,_,big⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
    (fun j => |N j|) Finset.univ_nonempty
  refine ⟨g,N,U,(N j).natAbs,d,u,?_,j,by simp⟩
  intro i
  simpa using big i (Finset.mem_univ i)

theorem Normal.pos (a : Normal A g N U H) : 0 < H := by
  obtain ⟨i,hi⟩ := exists_coord (dot_ne a.unit)
  have h : 0 < (H : ℤ) := (abs_pos.mpr hi).trans_le (a.bound i)
  exact_mod_cast h

theorem Centre.coprime (c : Centre T S n D A) (a : Normal A g N U H)
    (ps : PrimeSet S n M) (sp : p ∈ S) : IsCoprime (p : ℤ) (3 * g) := by
  obtain ⟨hp,_,good⟩ := ps p sp
  have pr := Nat.prime_iff_prime_int.mp hp
  apply pr.coprime_iff_not_dvd.mpr
  intro d
  rcases pr.dvd_or_dvd d with d | d
  · exact good (dvd_mul_of_dvd_left d _)
  have all (i : Fin 3) : (p : ℤ) ∣ A i := by
    apply pr.dvd_of_dvd_pow (n := 2)
    rw [show A i^2 = g*N i from congrFun a.data i]
    exact dvd_mul_of_dvd_left d _
  have m : (p : ℤ) ∣ n*D^3 := by
    rw [← c.value]
    exact dvd_add (dvd_add (dvd_pow (all 0) (by decide : (3:ℕ) ≠ 0))
        (dvd_pow (all 1) (by decide : (3:ℕ) ≠ 0)))
      (dvd_pow (all 2) (by decide : (3:ℕ) ≠ 0))
  rcases pr.dvd_or_dvd m with d | d
  · exact good (dvd_mul_of_dvd_right d _)
  obtain ⟨i,hi⟩ := c.minimal p hp (pr.dvd_of_dvd_pow d)
  exact hi (all i)

theorem Centre.mix (c : Centre T S n D A) (a : Normal A g N U H)
    (f : Family n C T) (ps : PrimeSet S n M) (mix : Mix S L)
    (pos : 0 < B*L) :
    IsCoprime (L : ℤ) (3*g) ∧ ∀ i, (L : ℤ) ∣ A i - D*T (B*L) i := by
  obtain ⟨p,sp,q,sq,ne,j,k,rfl⟩ := mix
  have pp := (ps p sp).1
  have pq := (ps q sq).1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  refine ⟨(c.coprime a ps sp).pow_left.mul_left (c.coprime a ps sq).pow_left,?_⟩
  intro i
  have a1 := (c.matchAt p sp).lift f pp j pos
    ((dvd_mul_right _ (q^k)).trans (dvd_mul_left _ _)) i
  have a2 := (c.matchAt q sq).lift f pq k pos
    ((dvd_mul_left _ (p^j)).trans (dvd_mul_left _ _)) i
  have cop := (((Nat.coprime_primes pp pq).mpr ne).pow j k).isCoprime
  rw [Nat.cast_pow,Nat.cast_pow] at cop
  exact cop.mul_dvd a1 a2

theorem Step.info (step : Step T S B H M v)
    (f : Family n (factor n M) T) (c : Centre T S n D A)
    (a : Normal A g N U H) (ps : PrimeSet S n M)
    (hn : n ≠ 0) (size : Sized T (factor n M) J)
    (large : J ≤ B) (pb : 0 < B) :
    Short B H n v ∧ dot v N = 0 ∧
    ∀ q : ℕ, 0 < q → B ∣ q → (B : ℤ) ∣ 3*polar v (T q) := by
  obtain ⟨L,m,mix,band,pm,sm,eq⟩ := step
  have lp := band.pos (Nat.mul_pos pb (pow_pos a.pos _))
  have pos := Nat.mul_pos pb lp
  have big := Nat.mul_pos pb (Nat.mul_pos pm lp)
  have short := step_strip hn (pm.trans_le sm) size band large pb a.pos pm sm eq
  have mul : B*L ∣ B*(m*L) := Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  have tan := tangent (Nat.cast_ne_zero.mpr pos.ne') (f.value _ pos)
    (f.value_down big mul) eq
  obtain ⟨cop,matchA⟩ := c.mix a f ps mix pos
  have dl : (L : ℤ) ∣ 3 * polar v (T (B*L)) :=
    (Int.ofNat_dvd.mpr (dvd_mul_left _ _)).trans tan
  have db : (B : ℤ) ∣ 3 * polar v (T (B*L)) :=
    (Int.ofNat_dvd.mpr (dvd_mul_right _ _)).trans tan
  refine ⟨short,?_,?_⟩
  · have z : (L : ℤ) ∣ 3*g*dot v N := by
      have h := dvd_add (dvd_mul_of_dvd_right (polar_change matchA v) 3)
        (dvd_mul_of_dvd_right dl (D^2))
      rw [polar_as_dot v A,a.data,dot_scale] at h
      convert h using 1 <;> try rfl
      ring
    obtain ⟨j,_,big⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
      (fun j => |v j|) Finset.univ_nonempty
    exact zero_of_small_dvd (cop.dvd_of_dvd_mul_left z)
      ((dot_bound (fun i => big i (Finset.mem_univ i)) a.bound).trans_lt
        (short_dot hn pb a.pos (short j) band))
  · intro r hr div
    have diff := f.pass pb hr pos div (dvd_mul_right _ _)
    exact (dvd_sub_left db).mp (Path.change v _ _ diff)

theorem same_endpoint {α : Type*} (f : Family n C T) (ps : PrimeSet S n M)
    (pb : 0 < B) (ph : 0 < H) (sp : p ∈ S) (sq : q ∈ S)
    (G : Vec → α) (keep : ∀ v, Step T S B H M v →
       ∀ (X : Vec) (k : ℤ), G (X + k • v) = G X) :
    G (T (B*(p^atExp (B*H^3) (ps p sp).1))) =
      G (T (B*(q^atExp (B*H^3) (ps q sq).1))) := by
  by_cases eq : p = q
  · subst p; rfl
  obtain ⟨hp,mp,_⟩ := ps p sp
  obtain ⟨hq,mq,_⟩ := ps q sq
  apply switch_pair (fun L => G (T (B*L))) hp hq mp mq (Nat.mul_pos pb (pow_pos ph 3))
  intro i j m mem b _
  have pl := b.pos (Nat.mul_pos pb (pow_pos ph 3))
  have pos := Nat.mul_pos pb pl
  have sm : 0 < m ∧ m ≤ M := by
    rcases mem with rfl | rfl
    · exact ⟨hp.pos,mp⟩
    · exact ⟨hq.pos,mq⟩
  have big := Nat.mul_pos pb (Nat.mul_pos sm.1 pl)
  have mul : B*(p^i*q^j) ∣ B*(m*(p^i*q^j)) := Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  obtain ⟨w,d⟩ := mk_delta (f.compat _ _ pos big mul)
  have s : Step T S B H M w :=
    ⟨_,_,⟨p,sp,q,sq,eq,i,j,rfl⟩,b,sm.1,sm.2,d⟩
  rw [d,keep _ s]

#print axioms getNormal
#print axioms Centre.mix
#print axioms Step.info
#print axioms same_endpoint

end ThreeCubesResearch.MeshSharp
