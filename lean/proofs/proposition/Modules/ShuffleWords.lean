import Mathlib

namespace ShuffleWords

open Finset

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev WordSpace (K : Type*) [Zero K] := Word →₀ K

variable {K : Type*} [Field K]

def firstCoefficient (caseThirteen : Bool) (x y : Letter) : K :=
  if (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨
      (caseThirteen = true ∧ x = 1 ∧ y = 0) then 1 else 0

noncomputable def shuffleWords (caseThirteen : Bool) (u v : Word) : (WordSpace K) :=
  Nat.rec (motive := fun _ => Word → Word → (WordSpace K))
    (fun _ _ => 0)
    (fun _ previous left right =>
      match left, right with
      | [], _ => Finsupp.single right 1
      | _, [] => Finsupp.single left 1
      | a :: leftTail, b :: rightTail =>
        firstCoefficient (K := K) caseThirteen a b •
            Finsupp.lmapDomain K K (List.cons a) (previous leftTail (b :: rightTail)) +
        firstCoefficient (K := K) caseThirteen b a •
            Finsupp.lmapDomain K K (List.cons b) (previous (a :: leftTail) rightTail))
    (u.length + v.length + 1) u v

noncomputable def product (caseThirteen : Bool) (x y : (WordSpace K)) : (WordSpace K) :=
  x.sum fun u r => y.sum fun v s => (r * s) • shuffleWords caseThirteen u v

noncomputable def word (u : Word) : (WordSpace K) := Finsupp.single u 1

theorem product_word (which : Bool) (u v : Word) :
    product which (word (K := K) u) (word (K := K) v) = shuffleWords which u v := by
  simp [product, word, Finsupp.sum_single_index]

noncomputable def productLinear (which : Bool) : (WordSpace K) →ₗ[K] (WordSpace K) →ₗ[K] (WordSpace K) :=
  Finsupp.lsum K (fun u => (LinearMap.lsmul K _).flip
    (Finsupp.lsum K (fun v => (LinearMap.lsmul K _).flip (shuffleWords which u v))))

theorem productLinear_eq (which : Bool) (x y : (WordSpace K)) :
    productLinear which x y = product which x y := by
  unfold productLinear product
  rw [Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  unfold Finsupp.sum
  apply sum_congr rfl
  intro u _
  simp only [LinearMap.flip_apply, LinearMap.lsmul_apply, LinearMap.smul_apply,
    Finsupp.lsum_apply, Finsupp.smul_sum, smul_smul]
  rfl

def grade (n : ℕ) : Submodule K (WordSpace K) := Finsupp.supported K K {u | u.length = n}

theorem word_grade (u : Word) : word (K := K) u ∈ grade u.length := by
  rw [grade, Finsupp.mem_supported']
  intro v h
  have hv : v ≠ u := fun e => h (by simp [e])
  simp [word, Finsupp.single_eq_of_ne hv]

def keepGrade (n : ℕ) (x : (WordSpace K)) : (WordSpace K) := x.filter fun u => u.length = n

theorem keepGrade_in (n : ℕ) (x : (WordSpace K)) : keepGrade n x ∈ grade n := by
  rw [grade, Finsupp.mem_supported']
  intro u hu
  simp [keepGrade, show u.length ≠ n from hu]

theorem keepGrade_eq {n : ℕ} {x : (WordSpace K)} (hx : x ∈ grade n) :
    keepGrade n x = x := by
  rw [grade, Finsupp.mem_supported'] at hx
  ext u
  by_cases hu : u.length = n
  · simp [keepGrade, hu]
  · simp [keepGrade, hu, hx u hu]

theorem grade_preimage (φ : (WordSpace K) ≃ₗ[K] (WordSpace K))
    (graded : ∀ u v : Word, v.length ≠ u.length → φ (word (K := K) u) v = 0)
    {n : ℕ} {x : (WordSpace K)} (hx : φ x ∈ grade n) : x ∈ grade n := by
  have commute (x : (WordSpace K)) : φ (keepGrade n x) = keepGrade n (φ x) := by
    induction x using Finsupp.induction_linear with
    | zero =>
      have z : keepGrade n (0 : (WordSpace K)) = 0 := by ext u; simp [keepGrade, Finsupp.filter_apply]
      rw [z, map_zero, z]
    | add u v hu hv =>
      simp only [keepGrade, Finsupp.filter_add, map_add] at hu hv ⊢
      rw [hu, hv]
    | single u a =>
      rw [show Finsupp.single u a = a • word (K := K) u by simp [word, Finsupp.smul_single]]
      simp only [keepGrade, Finsupp.filter_smul, map_smul]
      by_cases hu : u.length = n
      · have source : word (K := K) u ∈ grade n := hu ▸ word_grade u
        have target : φ (word (K := K) u) ∈ grade n := by
          rw [grade, Finsupp.mem_supported']
          intro v hv
          exact graded u v (hu ▸ hv)
        change a • φ (keepGrade n (word (K := K) u)) = a • keepGrade n (φ (word (K := K) u))
        rw [keepGrade_eq source, keepGrade_eq target]
      · have source : keepGrade n (word (K := K) u) = 0 := by
          ext v
          by_cases e : v = u
          · subst v
            simp [keepGrade, hu]
          · simp [keepGrade, word, Finsupp.filter_apply, Finsupp.single_eq_of_ne e]
        have target : keepGrade n (φ (word (K := K) u)) = 0 := by
          ext v
          by_cases e : v.length = n
          · have ne : v.length ≠ u.length := by rw [e]; exact Ne.symm hu
            simp [keepGrade, e, graded u v ne]
          · simp [keepGrade, e]
        change a • φ (keepGrade n (word (K := K) u)) = a • keepGrade n (φ (word (K := K) u))
        rw [source, target, map_zero]
  have fixed : keepGrade n x = x := φ.injective ((commute x).trans (keepGrade_eq hx))
  rw [← fixed]
  exact keepGrade_in n x

end ShuffleWords
