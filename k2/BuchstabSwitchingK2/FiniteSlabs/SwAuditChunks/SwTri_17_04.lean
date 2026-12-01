import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_24 : (checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 24).take 1) [] && checkCellF1Slice inv128Val 17 1 2 ((chunk17.certs.drop 24).take 1) && checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 24).take 1)) = true := by decide +kernel
theorem swCC_17_24 : ∀ c ∈ ((chunk17.certs.drop 24).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).1
theorem swF1_17_24 : ∀ c ∈ ((chunk17.certs.drop 24).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).2
theorem swF1R_17_24 : ∀ c ∈ ((chunk17.certs.drop 24).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_24).2

private theorem t_25 : (checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 25).take 1) [] && checkCellF1Slice inv128Val 17 1 2 ((chunk17.certs.drop 25).take 1) && checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 25).take 1)) = true := by decide +kernel
theorem swCC_17_25 : ∀ c ∈ ((chunk17.certs.drop 25).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).1
theorem swF1_17_25 : ∀ c ∈ ((chunk17.certs.drop 25).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).2
theorem swF1R_17_25 : ∀ c ∈ ((chunk17.certs.drop 25).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_25).2

private theorem t_26 : (checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 26).take 1) [] && checkCellF1Slice inv128Val 17 1 2 ((chunk17.certs.drop 26).take 1) && checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 26).take 1)) = true := by decide +kernel
theorem swCC_17_26 : ∀ c ∈ ((chunk17.certs.drop 26).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).1
theorem swF1_17_26 : ∀ c ∈ ((chunk17.certs.drop 26).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).2
theorem swF1R_17_26 : ∀ c ∈ ((chunk17.certs.drop 26).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_26).2

private theorem t_27 : (checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 27).take 1) [] && checkCellF1Slice inv128Val 17 1 2 ((chunk17.certs.drop 27).take 1) && checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 27).take 1)) = true := by decide +kernel
theorem swCC_17_27 : ∀ c ∈ ((chunk17.certs.drop 27).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).1
theorem swF1_17_27 : ∀ c ∈ ((chunk17.certs.drop 27).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).2
theorem swF1R_17_27 : ∀ c ∈ ((chunk17.certs.drop 27).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_27).2

private theorem t_28 : (checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 28).take 1) [] && checkCellF1Slice inv128Val 17 1 2 ((chunk17.certs.drop 28).take 1) && checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 28).take 1)) = true := by decide +kernel
theorem swCC_17_28 : ∀ c ∈ ((chunk17.certs.drop 28).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).1
theorem swF1_17_28 : ∀ c ∈ ((chunk17.certs.drop 28).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).2
theorem swF1R_17_28 : ∀ c ∈ ((chunk17.certs.drop 28).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_28).2

private theorem t_29 : (checkCellSlice inv128Val 17 2 2 ((chunk17.certs.drop 29).take 1) [] && checkCellF1Slice inv128Val 17 2 2 ((chunk17.certs.drop 29).take 1) && checkCellF1RoundedSlice inv128Val 17 2 2 ((chunk17.certs.drop 29).take 1)) = true := by decide +kernel
theorem swCC_17_29 : ∀ c ∈ ((chunk17.certs.drop 29).take 1), CellCheckValid inv128Val 17 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).1
theorem swF1_17_29 : ∀ c ∈ ((chunk17.certs.drop 29).take 1), CellSmoothedF1Valid inv128Val 17 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).2
theorem swF1R_17_29 : ∀ c ∈ ((chunk17.certs.drop 29).take 1), CellSmoothedF1RoundedValid inv128Val 17 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_29).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
