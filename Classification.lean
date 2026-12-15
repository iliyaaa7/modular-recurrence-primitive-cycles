import ConjectureOne
import MO513069

/-!
# Exact periods and gcd normalization for MathOverflow 513069

Iliya Ravesh (@iliyaaa7), assisted by OpenAI Codex.
This file proves the classification in ConjectureOne.lean using the original
construction. The positive fixed points show why the literal claim needs an
exception. Eventual periodicity for arbitrary seeds is outside this result.
-/

namespace PrimitivePeriodReview

/-- For a primitive tuple, scaling by s gives gcd exactly s. If d is
a common divisor, lcm(s,d) = s*k is also common, so k divides every entry
of the original tuple and must be one. -/
private theorem scale_gcd {N s : ℕ} {a : Fin N → ℕ} (hs : 0 < s)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ a i) → k = 1)
    {u : ℕ → ℕ} (hu : ∀ i : Fin N, u i.val = s * a i) : PeriodGcd N u s := by
  have common : ∀ i : Fin N, s ∣ u i.val := fun i => ⟨a i, hu i⟩
  refine ⟨common, ?_⟩
  intro d hd
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left s d
  have one : k = 1 := by
    apply primitive
    intro i
    have h := Nat.lcm_dvd (common i) (hd i)
    rw [hk, hu i] at h
    exact Nat.dvd_of_mul_dvd_mul_left hs h
  have h := Nat.dvd_lcm_right s d
  rwa [hk, one, Nat.mul_one] at h

/-- Use the same orbit for the recurrence, least period and normalization. -/
theorem toBasis {N : ℕ} {hN : 0 < N} {a : Fin N → ℕ}
    (ha : MO513069.IsPrimitiveCycleBasis hN a) : Basis N a := by
  obtain ⟨inj, _, prim, s, hs, rule⟩ := ha
  let idx (n : ℕ) : Fin N := ⟨n % N, Nat.mod_lt _ hN⟩
  let u (n : ℕ) := s * a (idx n)
  have hu (i : Fin N) : u i.val = s * a i := by
    have e : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact congrArg (fun j => s * a j) e
  have shift (n : ℕ) : idx (n+1) = MO513069.next hN (idx n) := by
    apply Fin.ext
    change (n+1) % N = (n % N + 1) % N
    rw [Nat.add_mod n 1 N, Nat.add_mod (n % N) 1 N, Nat.mod_mod]
  refine ⟨u, s, ⟨hN, ?_, ?_, ?_⟩, hs, scale_gcd hs prim hu, ?_⟩
  · intro n
    change s * a (idx ((n+1)+1)) = MO513069.advance (s * a (idx n)) (s * a (idx (n+1)))
    rw [shift (n+1), shift n]
    exact (rule (idx n)).symm
  · intro n
    have e : idx (n+N) = idx n := Fin.ext (Nat.add_mod_right n N)
    exact congrArg (fun i => s * a i) e
  · intro p hp per
    have eq : s * a (idx p) = s * a (idx 0) := by
      have h := per 0
      rw [Nat.zero_add] at h
      exact h
    have e := congrArg Fin.val (inj (Nat.eq_of_mul_eq_mul_left hs eq))
    exact Nat.le_of_dvd hp (Nat.dvd_of_mod_eq_zero (e.trans (Nat.zero_mod N)))
  · intro i
    rw [hu i, Nat.mul_div_cancel_left _ hs]

theorem fixed (a : Fin 1 → ℕ) : Basis 1 a ↔ a = fun _ => 1 := by
  constructor
  · rintro ⟨u, g, _, hg, ⟨divides, greatest⟩, norm⟩
    funext i
    have e : u i.val = g := Nat.dvd_antisymm
      (greatest _ (fun j => by rw [Subsingleton.elim j i])) (divides i)
    exact (norm i).trans (by rw [e, Nat.div_self hg])
  · rintro rfl
    exact toBasis MO513069.primitive_fixed_point

theorem noTwo : ¬ ∃ u : ℕ → ℕ, ExactCycle 2 u := by
  rintro ⟨u, _, rule, per, least⟩
  have one : Period u 1 := by
    intro n
    have first := rule n
    have second := rule (n+1)
    rw [per n] at first
    rw [per (n+1), show n+1+1 = n+2 by rfl, per n] at second
    exact (MO513069.no_two_cycle (u n) (u (n+1)) first.symm second.symm).symm
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (least 1 (by decide) one)

theorem classification : Classification := by
  refine ⟨?_, fixed, noTwo⟩
  intro N hN
  constructor
  · rintro ⟨f, inj, bases⟩
    by_cases h : N = 1
    · subst N
      have eq := ((fixed _).mp (bases 0)).trans ((fixed _).mp (bases 1)).symm
      exact False.elim (Nat.zero_ne_one (inj eq))
    by_cases k : N = 2
    · subst N
      obtain ⟨u, _, cycle, _⟩ := bases 0
      exact False.elim (noTwo ⟨u, cycle⟩)
    omega
  · intro h
    obtain ⟨f, bases, sep⟩ := MO513069.distinct_up_to_permutation N h
    exact ⟨f, fun {i j} eq => sep i j (Equiv.refl _) (congrFun eq),
      fun i => toBasis (bases i)⟩

theorem literal_false : ¬ AsAsked := by
  intro h
  have impossible := (classification.1 1 (by decide)).mp (h 1 (by decide) (by decide))
  omega

#print axioms PrimitivePeriodReview.classification
#print axioms PrimitivePeriodReview.literal_false
end PrimitivePeriodReview
