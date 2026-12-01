import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_36 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 36).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 36).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 36).take 1)) = true := by decide +kernel
theorem swCC_13_36 : ∀ c ∈ ((chunk13.certs.drop 36).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_36).1).1
theorem swF1_13_36 : ∀ c ∈ ((chunk13.certs.drop 36).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_36).1).2
theorem swF1R_13_36 : ∀ c ∈ ((chunk13.certs.drop 36).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_36).2

private theorem t_37 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 37).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 37).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 37).take 1)) = true := by decide +kernel
theorem swCC_13_37 : ∀ c ∈ ((chunk13.certs.drop 37).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_37).1).1
theorem swF1_13_37 : ∀ c ∈ ((chunk13.certs.drop 37).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_37).1).2
theorem swF1R_13_37 : ∀ c ∈ ((chunk13.certs.drop 37).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_37).2

private theorem t_38 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 38).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 38).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 38).take 1)) = true := by decide +kernel
theorem swCC_13_38 : ∀ c ∈ ((chunk13.certs.drop 38).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_38).1).1
theorem swF1_13_38 : ∀ c ∈ ((chunk13.certs.drop 38).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_38).1).2
theorem swF1R_13_38 : ∀ c ∈ ((chunk13.certs.drop 38).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_38).2

private theorem t_39 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 39).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 39).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 39).take 1)) = true := by decide +kernel
theorem swCC_13_39 : ∀ c ∈ ((chunk13.certs.drop 39).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_39).1).1
theorem swF1_13_39 : ∀ c ∈ ((chunk13.certs.drop 39).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_39).1).2
theorem swF1R_13_39 : ∀ c ∈ ((chunk13.certs.drop 39).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_39).2

private theorem t_40 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 40).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 40).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 40).take 1)) = true := by decide +kernel
theorem swCC_13_40 : ∀ c ∈ ((chunk13.certs.drop 40).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_40).1).1
theorem swF1_13_40 : ∀ c ∈ ((chunk13.certs.drop 40).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_40).1).2
theorem swF1R_13_40 : ∀ c ∈ ((chunk13.certs.drop 40).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_40).2

private theorem t_41 : (checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 41).take 1) [] && checkCellF1Slice inv128Val 13 8 8 ((chunk13.certs.drop 41).take 1) && checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 41).take 1)) = true := by decide +kernel
theorem swCC_13_41 : ∀ c ∈ ((chunk13.certs.drop 41).take 1), CellCheckValid inv128Val 13 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_41).1).1
theorem swF1_13_41 : ∀ c ∈ ((chunk13.certs.drop 41).take 1), CellSmoothedF1Valid inv128Val 13 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_41).1).2
theorem swF1R_13_41 : ∀ c ∈ ((chunk13.certs.drop 41).take 1), CellSmoothedF1RoundedValid inv128Val 13 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_41).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
