import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_18 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 18).take 1) ((missIds_11.drop 18).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 18).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 18).take 1)) = true := by decide +kernel
theorem swCC_11_18 : ∀ c ∈ ((chunk11.certs.drop 18).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_18).1).1
theorem swF1_11_18 : ∀ c ∈ ((chunk11.certs.drop 18).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_18).1).2
theorem swF1R_11_18 : ∀ c ∈ ((chunk11.certs.drop 18).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_18).2

private theorem t_19 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 19).take 1) ((missIds_11.drop 19).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 19).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 19).take 1)) = true := by decide +kernel
theorem swCC_11_19 : ∀ c ∈ ((chunk11.certs.drop 19).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_19).1).1
theorem swF1_11_19 : ∀ c ∈ ((chunk11.certs.drop 19).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_19).1).2
theorem swF1R_11_19 : ∀ c ∈ ((chunk11.certs.drop 19).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_19).2

private theorem t_20 : (checkCellSlice inv128Val 11 16 16 ((chunk11.certs.drop 20).take 1) ((missIds_11.drop 20).take 1) && checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 20).take 1) && checkCellF1RoundedSlice inv128Val 11 16 16 ((chunk11.certs.drop 20).take 1)) = true := by decide +kernel
theorem swCC_11_20 : ∀ c ∈ ((chunk11.certs.drop 20).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_20).1).1
theorem swF1_11_20 : ∀ c ∈ ((chunk11.certs.drop 20).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_20).1).2
theorem swF1R_11_20 : ∀ c ∈ ((chunk11.certs.drop 20).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_20).2

private theorem t_21 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 21).take 1) ((missIds_11.drop 21).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 21).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 21).take 1)) = true := by decide +kernel
theorem swCC_11_21 : ∀ c ∈ ((chunk11.certs.drop 21).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_21).1).1
theorem swF1_11_21 : ∀ c ∈ ((chunk11.certs.drop 21).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_21).1).2
theorem swF1R_11_21 : ∀ c ∈ ((chunk11.certs.drop 21).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_21).2

private theorem t_22 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 22).take 1) ((missIds_11.drop 22).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 22).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 22).take 1)) = true := by decide +kernel
theorem swCC_11_22 : ∀ c ∈ ((chunk11.certs.drop 22).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_22).1).1
theorem swF1_11_22 : ∀ c ∈ ((chunk11.certs.drop 22).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_22).1).2
theorem swF1R_11_22 : ∀ c ∈ ((chunk11.certs.drop 22).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_22).2

private theorem t_23 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 23).take 1) ((missIds_11.drop 23).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 23).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 23).take 1)) = true := by decide +kernel
theorem swCC_11_23 : ∀ c ∈ ((chunk11.certs.drop 23).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_23).1).1
theorem swF1_11_23 : ∀ c ∈ ((chunk11.certs.drop 23).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_23).1).2
theorem swF1R_11_23 : ∀ c ∈ ((chunk11.certs.drop 23).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_23).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
