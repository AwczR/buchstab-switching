import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_12 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 12).take 1) ((missIds_05.drop 12).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 12).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 12).take 1)) = true := by decide +kernel
theorem swCC_05_12 : ∀ c ∈ ((chunk05.certs.drop 12).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).1
theorem swF1_05_12 : ∀ c ∈ ((chunk05.certs.drop 12).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).2
theorem swF1R_05_12 : ∀ c ∈ ((chunk05.certs.drop 12).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_12).2

private theorem t_13 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 13).take 1) ((missIds_05.drop 13).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 13).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 13).take 1)) = true := by decide +kernel
theorem swCC_05_13 : ∀ c ∈ ((chunk05.certs.drop 13).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).1
theorem swF1_05_13 : ∀ c ∈ ((chunk05.certs.drop 13).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).2
theorem swF1R_05_13 : ∀ c ∈ ((chunk05.certs.drop 13).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_13).2

private theorem t_14 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 14).take 1) ((missIds_05.drop 14).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 14).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 14).take 1)) = true := by decide +kernel
theorem swCC_05_14 : ∀ c ∈ ((chunk05.certs.drop 14).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).1
theorem swF1_05_14 : ∀ c ∈ ((chunk05.certs.drop 14).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).2
theorem swF1R_05_14 : ∀ c ∈ ((chunk05.certs.drop 14).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_14).2

private theorem t_15 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 15).take 1) ((missIds_05.drop 15).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 15).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 15).take 1)) = true := by decide +kernel
theorem swCC_05_15 : ∀ c ∈ ((chunk05.certs.drop 15).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).1
theorem swF1_05_15 : ∀ c ∈ ((chunk05.certs.drop 15).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).2
theorem swF1R_05_15 : ∀ c ∈ ((chunk05.certs.drop 15).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_15).2

private theorem t_16 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 16).take 1) ((missIds_05.drop 16).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 16).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 16).take 1)) = true := by decide +kernel
theorem swCC_05_16 : ∀ c ∈ ((chunk05.certs.drop 16).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).1
theorem swF1_05_16 : ∀ c ∈ ((chunk05.certs.drop 16).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).2
theorem swF1R_05_16 : ∀ c ∈ ((chunk05.certs.drop 16).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_16).2

private theorem t_17 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 17).take 1) ((missIds_05.drop 17).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 17).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 17).take 1)) = true := by decide +kernel
theorem swCC_05_17 : ∀ c ∈ ((chunk05.certs.drop 17).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).1
theorem swF1_05_17 : ∀ c ∈ ((chunk05.certs.drop 17).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).2
theorem swF1R_05_17 : ∀ c ∈ ((chunk05.certs.drop 17).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_17).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
