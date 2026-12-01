import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 72).take 1) ((missIds_01.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_01_72 : ∀ c ∈ ((chunk01.certs.drop 72).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).1
theorem swF1R_01_72 : ∀ c ∈ ((chunk01.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 73).take 1) ((missIds_01.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_01_73 : ∀ c ∈ ((chunk01.certs.drop 73).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).1
theorem swF1R_01_73 : ∀ c ∈ ((chunk01.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

private theorem t_74 : (checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 74).take 1) ((missIds_01.drop 74).take 1) && checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 74).take 1)) = true := by decide +kernel
theorem swCC_01_74 : ∀ c ∈ ((chunk01.certs.drop 74).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).1
theorem swF1R_01_74 : ∀ c ∈ ((chunk01.certs.drop 74).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).2

private theorem t_75 : (checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 75).take 1) ((missIds_01.drop 75).take 1) && checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 75).take 1)) = true := by decide +kernel
theorem swCC_01_75 : ∀ c ∈ ((chunk01.certs.drop 75).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).1
theorem swF1R_01_75 : ∀ c ∈ ((chunk01.certs.drop 75).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).2

private theorem t_76 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 76).take 1) ((missIds_01.drop 76).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 76).take 1)) = true := by decide +kernel
theorem swCC_01_76 : ∀ c ∈ ((chunk01.certs.drop 76).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).1
theorem swF1R_01_76 : ∀ c ∈ ((chunk01.certs.drop 76).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).2

private theorem t_77 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 77).take 1) ((missIds_01.drop 77).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 77).take 1)) = true := by decide +kernel
theorem swCC_01_77 : ∀ c ∈ ((chunk01.certs.drop 77).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).1
theorem swF1R_01_77 : ∀ c ∈ ((chunk01.certs.drop 77).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
