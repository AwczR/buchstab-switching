import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 72).take 1) ((missIds_10.drop 72).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_10_72 : ∀ c ∈ ((chunk10.certs.drop 72).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).1
theorem swF1_10_72 : ∀ c ∈ ((chunk10.certs.drop 72).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).2
theorem swF1R_10_72 : ∀ c ∈ ((chunk10.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 73).take 1) ((missIds_10.drop 73).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_10_73 : ∀ c ∈ ((chunk10.certs.drop 73).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).1
theorem swF1_10_73 : ∀ c ∈ ((chunk10.certs.drop 73).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).2
theorem swF1R_10_73 : ∀ c ∈ ((chunk10.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

private theorem t_74 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 74).take 1) ((missIds_10.drop 74).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 74).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 74).take 1)) = true := by decide +kernel
theorem swCC_10_74 : ∀ c ∈ ((chunk10.certs.drop 74).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).1
theorem swF1_10_74 : ∀ c ∈ ((chunk10.certs.drop 74).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).2
theorem swF1R_10_74 : ∀ c ∈ ((chunk10.certs.drop 74).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).2

private theorem t_75 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 75).take 1) ((missIds_10.drop 75).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 75).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 75).take 1)) = true := by decide +kernel
theorem swCC_10_75 : ∀ c ∈ ((chunk10.certs.drop 75).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).1
theorem swF1_10_75 : ∀ c ∈ ((chunk10.certs.drop 75).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).2
theorem swF1R_10_75 : ∀ c ∈ ((chunk10.certs.drop 75).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).2

private theorem t_76 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 76).take 1) ((missIds_10.drop 76).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 76).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 76).take 1)) = true := by decide +kernel
theorem swCC_10_76 : ∀ c ∈ ((chunk10.certs.drop 76).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).1
theorem swF1_10_76 : ∀ c ∈ ((chunk10.certs.drop 76).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).2
theorem swF1R_10_76 : ∀ c ∈ ((chunk10.certs.drop 76).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).2

private theorem t_77 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 77).take 1) ((missIds_10.drop 77).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 77).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 77).take 1)) = true := by decide +kernel
theorem swCC_10_77 : ∀ c ∈ ((chunk10.certs.drop 77).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).1
theorem swF1_10_77 : ∀ c ∈ ((chunk10.certs.drop 77).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).2
theorem swF1R_10_77 : ∀ c ∈ ((chunk10.certs.drop 77).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
