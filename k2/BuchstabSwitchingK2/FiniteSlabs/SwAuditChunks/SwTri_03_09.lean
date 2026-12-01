import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_54 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 54).take 1) ((missIds_03.drop 54).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 54).take 1)) = true := by decide +kernel
theorem swCC_03_54 : ∀ c ∈ ((chunk03.certs.drop 54).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_54).1
theorem swF1R_03_54 : ∀ c ∈ ((chunk03.certs.drop 54).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_54).2

private theorem t_55 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 55).take 1) ((missIds_03.drop 55).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 55).take 1)) = true := by decide +kernel
theorem swCC_03_55 : ∀ c ∈ ((chunk03.certs.drop 55).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_55).1
theorem swF1R_03_55 : ∀ c ∈ ((chunk03.certs.drop 55).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_55).2

private theorem t_56 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 56).take 1) ((missIds_03.drop 56).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 56).take 1)) = true := by decide +kernel
theorem swCC_03_56 : ∀ c ∈ ((chunk03.certs.drop 56).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_56).1
theorem swF1R_03_56 : ∀ c ∈ ((chunk03.certs.drop 56).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_56).2

private theorem t_57 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 57).take 1) ((missIds_03.drop 57).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 57).take 1)) = true := by decide +kernel
theorem swCC_03_57 : ∀ c ∈ ((chunk03.certs.drop 57).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_57).1
theorem swF1R_03_57 : ∀ c ∈ ((chunk03.certs.drop 57).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_57).2

private theorem t_58 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 58).take 1) ((missIds_03.drop 58).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 58).take 1)) = true := by decide +kernel
theorem swCC_03_58 : ∀ c ∈ ((chunk03.certs.drop 58).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_58).1
theorem swF1R_03_58 : ∀ c ∈ ((chunk03.certs.drop 58).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_58).2

private theorem t_59 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 59).take 1) ((missIds_03.drop 59).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 59).take 1)) = true := by decide +kernel
theorem swCC_03_59 : ∀ c ∈ ((chunk03.certs.drop 59).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_59).1
theorem swF1R_03_59 : ∀ c ∈ ((chunk03.certs.drop 59).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_59).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
