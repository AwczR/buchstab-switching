import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_48 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 48).take 1) ((missIds_03.drop 48).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 48).take 1)) = true := by decide +kernel
theorem swCC_03_48 : ∀ c ∈ ((chunk03.certs.drop 48).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).1
theorem swF1R_03_48 : ∀ c ∈ ((chunk03.certs.drop 48).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).2

private theorem t_49 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 49).take 1) ((missIds_03.drop 49).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 49).take 1)) = true := by decide +kernel
theorem swCC_03_49 : ∀ c ∈ ((chunk03.certs.drop 49).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).1
theorem swF1R_03_49 : ∀ c ∈ ((chunk03.certs.drop 49).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).2

private theorem t_50 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 50).take 1) ((missIds_03.drop 50).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 50).take 1)) = true := by decide +kernel
theorem swCC_03_50 : ∀ c ∈ ((chunk03.certs.drop 50).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).1
theorem swF1R_03_50 : ∀ c ∈ ((chunk03.certs.drop 50).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).2

private theorem t_51 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 51).take 1) ((missIds_03.drop 51).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 51).take 1)) = true := by decide +kernel
theorem swCC_03_51 : ∀ c ∈ ((chunk03.certs.drop 51).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).1
theorem swF1R_03_51 : ∀ c ∈ ((chunk03.certs.drop 51).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).2

private theorem t_52 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 52).take 1) ((missIds_03.drop 52).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 52).take 1)) = true := by decide +kernel
theorem swCC_03_52 : ∀ c ∈ ((chunk03.certs.drop 52).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).1
theorem swF1R_03_52 : ∀ c ∈ ((chunk03.certs.drop 52).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).2

private theorem t_53 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 53).take 1) ((missIds_03.drop 53).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 53).take 1)) = true := by decide +kernel
theorem swCC_03_53 : ∀ c ∈ ((chunk03.certs.drop 53).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).1
theorem swF1R_03_53 : ∀ c ∈ ((chunk03.certs.drop 53).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
