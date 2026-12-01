import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_12 : (checkCellSlice inv128Val 11 16 16 ((chunk11.certs.drop 12).take 1) ((missIds_11.drop 12).take 1) && checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 12).take 1) && checkCellF1RoundedSlice inv128Val 11 16 16 ((chunk11.certs.drop 12).take 1)) = true := by decide +kernel
theorem swCC_11_12 : ∀ c ∈ ((chunk11.certs.drop 12).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).1
theorem swF1_11_12 : ∀ c ∈ ((chunk11.certs.drop 12).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_12).1).2
theorem swF1R_11_12 : ∀ c ∈ ((chunk11.certs.drop 12).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_12).2

private theorem t_13 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 13).take 1) ((missIds_11.drop 13).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 13).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 13).take 1)) = true := by decide +kernel
theorem swCC_11_13 : ∀ c ∈ ((chunk11.certs.drop 13).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).1
theorem swF1_11_13 : ∀ c ∈ ((chunk11.certs.drop 13).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_13).1).2
theorem swF1R_11_13 : ∀ c ∈ ((chunk11.certs.drop 13).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_13).2

private theorem t_14 : (checkCellSlice inv128Val 11 16 16 ((chunk11.certs.drop 14).take 1) ((missIds_11.drop 14).take 1) && checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 14).take 1) && checkCellF1RoundedSlice inv128Val 11 16 16 ((chunk11.certs.drop 14).take 1)) = true := by decide +kernel
theorem swCC_11_14 : ∀ c ∈ ((chunk11.certs.drop 14).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).1
theorem swF1_11_14 : ∀ c ∈ ((chunk11.certs.drop 14).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_14).1).2
theorem swF1R_11_14 : ∀ c ∈ ((chunk11.certs.drop 14).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_14).2

private theorem t_15 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 15).take 1) ((missIds_11.drop 15).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 15).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 15).take 1)) = true := by decide +kernel
theorem swCC_11_15 : ∀ c ∈ ((chunk11.certs.drop 15).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).1
theorem swF1_11_15 : ∀ c ∈ ((chunk11.certs.drop 15).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_15).1).2
theorem swF1R_11_15 : ∀ c ∈ ((chunk11.certs.drop 15).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_15).2

private theorem t_16 : (checkCellSlice inv128Val 11 16 16 ((chunk11.certs.drop 16).take 1) ((missIds_11.drop 16).take 1) && checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 16).take 1) && checkCellF1RoundedSlice inv128Val 11 16 16 ((chunk11.certs.drop 16).take 1)) = true := by decide +kernel
theorem swCC_11_16 : ∀ c ∈ ((chunk11.certs.drop 16).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).1
theorem swF1_11_16 : ∀ c ∈ ((chunk11.certs.drop 16).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_16).1).2
theorem swF1R_11_16 : ∀ c ∈ ((chunk11.certs.drop 16).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_16).2

private theorem t_17 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 17).take 1) ((missIds_11.drop 17).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 17).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 17).take 1)) = true := by decide +kernel
theorem swCC_11_17 : ∀ c ∈ ((chunk11.certs.drop 17).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).1
theorem swF1_11_17 : ∀ c ∈ ((chunk11.certs.drop 17).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_17).1).2
theorem swF1R_11_17 : ∀ c ∈ ((chunk11.certs.drop 17).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_17).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
