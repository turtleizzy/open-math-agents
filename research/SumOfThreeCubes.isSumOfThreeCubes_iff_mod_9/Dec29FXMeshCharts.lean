import Dec29FXMeshLocal

/-! Make labels finite by capping moduli outside the simplex. Verify
the affine rank and the local slice data on actual small patches. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact MeshIncidence Finset

theorem Model.proper_of_det {L : Equations} (u : Model L)
    (h : ∀ v ∈ u.rows, ∀ w ∈ u.rows, ∀ x ∈ u.rows, det v w x = 0) :
    proper L := by
  let e : Vec := ![1,0,0]
  let f : Vec := ![0,1,0]
  have ne : cross e f ≠ 0 := by
    intro bad
    have a := congrFun bad 2
    simp [cross,e,f] at a
  by_cases ind : ∃ v ∈ u.rows, ∃ w ∈ u.rows, cross v w ≠ 0
  · obtain ⟨v,hv,w,hw,n⟩ := ind
    refine ⟨_,⟨dot u.base (cross v w),(u.iff_mem _ _).mpr ⟨rfl,?_⟩⟩,n⟩
    intro x hx
    exact normal_of_pair one_ne_zero (one_smul ℤ _).symm x (h v hv w hw x hx)
  push Not at ind
  by_contra bad
  have all (a : Vec) : Direction L a := by
    intro b hb
    have : b = 0 := by_contra fun nb => bad ⟨b,hb,nb⟩
    simp [this,dot]
  obtain ⟨v,hv,n⟩ := u.varies (by
    intro g
    exact bad ⟨e,g _,by intro eq; simp [eq,cross_zero] at ne⟩)
  exact ne (parallel_trans (flip_cross (u.transfer (ind _ hv) (all e)))
    (flip_cross (u.transfer (ind _ hv) (all f))) n)

def selection (T : ℕ → Vec) (Q : ℕ) (s : Finset (Fin (Q+1))) : Equations :=
  {z | ∀ q ∈ s, dot (T q.val) z.1 = z.2}

abbrev Label (T : ℕ → Vec) (Q : ℕ) := ↥(Set.range (selection T Q))

variable {S : Finset ℕ} {n : ℤ} {M Q t J : ℕ} {T : ℕ → Vec}
  {A : Finset ↥S} {P D : Finset (Coord ↥S)}

noncomputable def index (Q : ℕ) (x : Coord ↥S) : Fin (Q+1) :=
  ⟨min Q (weight Q 0 x), Nat.lt_succ_of_le (min_le_left _ _)⟩

noncomputable def chart (T : ℕ → Vec) (Q : ℕ) (P : Finset (Coord ↥S)) : Label T Q :=
  ⟨selection T Q (P.image (index Q)),P.image (index Q),rfl⟩

theorem chart_mem (ps : PrimeSet S n M) (big : 2 ≤ Q) (len : A.card ≤ 4)
    (h : Patch A (resolution Q) P) (a : Vec) (k : ℤ) :
    (a,k) ∈ (chart T Q P).val ↔ ∀ x ∈ P, dot (T (weight Q 0 x)) a = k := by
  change (∀ q ∈ P.image (index Q), dot (T q.val) a = k) ↔ _
  rw [forall_mem_image]
  have hj (x) (hx : x ∈ P) : (index Q x).val = weight Q 0 x :=
    min_eq_right (weight_bounds ps big (h.support x hx) len 0).1
  exact forall_congr' fun x => forall_congr' fun hx => by rw [hj _ hx]

theorem chart_mono (inc : D ⊆ P) : (chart T Q P).val ⊆ (chart T Q D).val :=
  fun _ h q hq => h q (image_mono (index Q) inc hq)

theorem dot_translate (X v a : Vec) (m : ℤ) : dot (X + m • v) a = dot X a + m * dot v a := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem chart_slice (fam : Family n (factor n M) T) (ps : PrimeSet S n M)
    (size : Sized T (factor n M) J)
    (hn : n ≠ 0) (pm : 0 < M) (ht : 2 ≤ t) (tm : M^8 ≤ t) (jt : J ≤ t)
    (len : A.card ≤ 4) (h : Patch A (resolution (t^234)) P) (ne : P.Nonempty) :
    proper (chart T (t^234) P).val ∧
    Nonempty (Slice T n t (primesOf A) (chart T (t^234) P).val) := by
  obtain ⟨x,hx⟩ := ne
  let Q := t^234
  let q : Coord ↥S → ℕ := weight Q 0
  let m := weight Q 1 x
  let R : Set Vec := {v | ∃ y ∈ P, T (q y) = T (q x) + (m:ℤ) • v}
  have hx' := h.support x hx
  have big : 2 ≤ Q := level_large ht
  have mp : 0 < m := weight_pos ps _ _ _
  have mn := (show (0:ℤ) < m by exact_mod_cast mp).ne'
  have qp (y : Coord ↥S) : 0 < q y := weight_pos ps _ _ _
  have good : t^234 ≤ m*M^8 := (weight_bounds ps big hx' len 1).2
  have grow : t^233 ≤ m := core_large ht tm good
  have div (y) (hy : y ∈ P) : m ∣ q y :=
    weight_close ps big hx' (h.support _ hy) (h.diameter _ hx _ hy)
  have jq (y) (hy : y ∈ P) : J ≤ q y :=
    jt.trans ((Nat.le_self_pow (by decide : (233:ℕ) ≠ 0) t).trans
      (grow.trans (Nat.le_of_dvd (qp _) (div y hy))))
  have qt (y) (hy : y ∈ P) : q y ≤ t^234 :=
    (weight_bounds ps big (h.support y hy) len 0).1
  have tight (v) (hv : v ∈ R) : Slender M t v := by
    obtain ⟨y,hy,eq⟩ := hv
    exact core_step size hn pm mp good (jq x hx) (qt x hx) (jq y hy) (qt y hy) eq
  have cop : IsCoprime (m:ℤ) (3*n) := weight_coprime ps _ _ _
  have base := fam.value_down (qp _) (div _ hx)
  have level : (m:ℤ) ∣ cube (T (q x)) - n :=
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans base
  have tan (v) (hv : v ∈ R) : (m:ℤ) ∣ polar v (T (q x)) := by
    obtain ⟨y,hy,eq⟩ := hv
    exact cop.of_mul_right_left.dvd_of_dvd_mul_left
      (tangent mn base (fam.value_down (qp _) (div y hy)) eq)
  have iff_mem (a : Vec) (k : ℤ) :
      (a,k) ∈ (chart T Q P).val ↔ dot (T (q x)) a = k ∧ ∀ v ∈ R, dot v a = 0 := by
    rw [chart_mem ps big len h]
    constructor
    · intro f
      refine ⟨f x hx,?_⟩
      intro v hv
      obtain ⟨y,hy,eq⟩ := hv
      have z : dot (T (q y)) a = dot (T (q x)) a := (f y hy).trans (f x hx).symm
      rw [eq,dot_translate,add_eq_left] at z
      exact (mul_eq_zero.mp z).resolve_left mn
    · rintro ⟨z,f⟩ y hy
      obtain ⟨v,eq⟩ := mk_delta (fam.pass mp (qp y) (qp x) (div y hy) (div x hx))
      change dot (T (q y)) a = k
      rw [eq,dot_translate,z,f v ⟨y,hy,eq⟩,mul_zero,add_zero]
  let u : Model (chart T Q P).val := ⟨T (q x),R,iff_mem⟩
  constructor
  · apply u.proper_of_det
    intro v hv w hw z hz
    exact det_shrunk pm mp good (tight v hv) (tight w hw) (tight z hz)
      (det_divisible cop.of_mul_right_right level (tan v hv) (tan w hw) (tan z hz))
  · exact ⟨⟨u,q x,m,qp x,mp,rfl,div x hx,grow,weight_support ps hx',
      core_upper size hn pm (jq x hx) (qt x hx),
      fun v hv i => width_of_step pm (tight v hv i),tan,level⟩⟩

#print axioms Model.proper_of_det
#print axioms chart_mem
#print axioms chart_slice

end ThreeCubesResearch.MeshSharp
