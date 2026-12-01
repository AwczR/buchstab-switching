import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_18 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 18).take 1) ((missIds_02.drop 18).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 18).take 1)) = true := by decide +kernel
theorem swCC_02_18 : ∀ c ∈ ((chunk02.certs.drop 18).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_18).1
theorem swF1R_02_18 : ∀ c ∈ ((chunk02.certs.drop 18).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_18).2

private theorem t_19 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 19).take 1) ((missIds_02.drop 19).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 19).take 1)) = true := by decide +kernel
theorem swCC_02_19 : ∀ c ∈ ((chunk02.certs.drop 19).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_19).1
theorem swF1R_02_19 : ∀ c ∈ ((chunk02.certs.drop 19).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_19).2

private theorem t_20 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 20).take 1) ((missIds_02.drop 20).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 20).take 1)) = true := by decide +kernel
theorem swCC_02_20 : ∀ c ∈ ((chunk02.certs.drop 20).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_20).1
theorem swF1R_02_20 : ∀ c ∈ ((chunk02.certs.drop 20).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_20).2

private theorem t_21 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 21).take 1) ((missIds_02.drop 21).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 21).take 1)) = true := by decide +kernel
theorem swCC_02_21 : ∀ c ∈ ((chunk02.certs.drop 21).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_21).1
theorem swF1R_02_21 : ∀ c ∈ ((chunk02.certs.drop 21).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_21).2

private theorem t_22 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 22).take 1) ((missIds_02.drop 22).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 22).take 1)) = true := by decide +kernel
theorem swCC_02_22 : ∀ c ∈ ((chunk02.certs.drop 22).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_22).1
theorem swF1R_02_22 : ∀ c ∈ ((chunk02.certs.drop 22).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_22).2

private theorem t_23 : (checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 23).take 1) ((missIds_02.drop 23).take 1) && checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 23).take 1)) = true := by decide +kernel
theorem swCC_02_23 : ∀ c ∈ ((chunk02.certs.drop 23).take 1), CellCheckValid inv128Val 2 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_23).1
theorem swF1R_02_23 : ∀ c ∈ ((chunk02.certs.drop 23).take 1), CellSmoothedF1RoundedValid inv128Val 2 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_23).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
