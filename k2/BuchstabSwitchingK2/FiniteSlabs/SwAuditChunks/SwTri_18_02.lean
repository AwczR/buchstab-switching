import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_12 : (checkCellSlice inv128Val 18 2 4 ((chunk18.certs.drop 12).take 1) [] && checkCellF1Slice inv128Val 18 2 4 ((chunk18.certs.drop 12).take 1) && checkCellF1RoundedSlice inv128Val 18 2 4 ((chunk18.certs.drop 12).take 1)) = true := by decide +kernel
theorem swCC_18_12 : ∀ c ∈ ((chunk18.certs.drop 12).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).1
theorem swF1_18_12 : ∀ c ∈ ((chunk18.certs.drop 12).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).2
theorem swF1R_18_12 : ∀ c ∈ ((chunk18.certs.drop 12).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_12).2

private theorem t_13 : (checkCellSlice inv128Val 18 2 4 ((chunk18.certs.drop 13).take 1) [] && checkCellF1Slice inv128Val 18 2 4 ((chunk18.certs.drop 13).take 1) && checkCellF1RoundedSlice inv128Val 18 2 4 ((chunk18.certs.drop 13).take 1)) = true := by decide +kernel
theorem swCC_18_13 : ∀ c ∈ ((chunk18.certs.drop 13).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).1
theorem swF1_18_13 : ∀ c ∈ ((chunk18.certs.drop 13).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).2
theorem swF1R_18_13 : ∀ c ∈ ((chunk18.certs.drop 13).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_13).2

private theorem t_14 : (checkCellSlice inv128Val 18 1 16 ((chunk18.certs.drop 14).take 1) [] && checkCellF1Slice inv128Val 18 1 16 ((chunk18.certs.drop 14).take 1) && checkCellF1RoundedSlice inv128Val 18 1 16 ((chunk18.certs.drop 14).take 1)) = true := by decide +kernel
theorem swCC_18_14 : ∀ c ∈ ((chunk18.certs.drop 14).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).1
theorem swF1_18_14 : ∀ c ∈ ((chunk18.certs.drop 14).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).2
theorem swF1R_18_14 : ∀ c ∈ ((chunk18.certs.drop 14).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_14).2

private theorem t_15 : (checkCellSlice inv128Val 18 1 16 ((chunk18.certs.drop 15).take 1) [] && checkCellF1Slice inv128Val 18 1 16 ((chunk18.certs.drop 15).take 1) && checkCellF1RoundedSlice inv128Val 18 1 16 ((chunk18.certs.drop 15).take 1)) = true := by decide +kernel
theorem swCC_18_15 : ∀ c ∈ ((chunk18.certs.drop 15).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).1
theorem swF1_18_15 : ∀ c ∈ ((chunk18.certs.drop 15).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).2
theorem swF1R_18_15 : ∀ c ∈ ((chunk18.certs.drop 15).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_15).2

private theorem t_16 : (checkCellSlice inv128Val 18 1 16 ((chunk18.certs.drop 16).take 1) [] && checkCellF1Slice inv128Val 18 1 16 ((chunk18.certs.drop 16).take 1) && checkCellF1RoundedSlice inv128Val 18 1 16 ((chunk18.certs.drop 16).take 1)) = true := by decide +kernel
theorem swCC_18_16 : ∀ c ∈ ((chunk18.certs.drop 16).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).1
theorem swF1_18_16 : ∀ c ∈ ((chunk18.certs.drop 16).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).2
theorem swF1R_18_16 : ∀ c ∈ ((chunk18.certs.drop 16).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_16).2

private theorem t_17 : (checkCellSlice inv128Val 18 1 8 ((chunk18.certs.drop 17).take 1) [] && checkCellF1Slice inv128Val 18 1 8 ((chunk18.certs.drop 17).take 1) && checkCellF1RoundedSlice inv128Val 18 1 8 ((chunk18.certs.drop 17).take 1)) = true := by decide +kernel
theorem swCC_18_17 : ∀ c ∈ ((chunk18.certs.drop 17).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).1
theorem swF1_18_17 : ∀ c ∈ ((chunk18.certs.drop 17).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).2
theorem swF1R_18_17 : ∀ c ∈ ((chunk18.certs.drop 17).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_17).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
