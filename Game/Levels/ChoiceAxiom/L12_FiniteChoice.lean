import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 12
Title "有限個の選択関数の存在：数学的帰納法"

Introduction "各有限段階の存在を帰納法で証明します。Classical.choose を使わず、存在命題から有限回証人を取り出す構成です。全ての有限段階に選択関数があるだけでは、無限全体の一つの選択関数は保証されません。"

/-- 有限個の選択関数の存在：数学的帰納法。 -/
Statement {α : Type*} (n : ℕ) : ∀ A : Fin n → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin n → α, TextII.IsChoiceFunction A c := by
  Hint "基底段階と帰納段階を自然数の帰納原理に渡します。"
  Hint (hidden := true) "入力例：`exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n`。変数名は画面に合わせてください。"
  exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n

NewTheorem TextII.finiteChoiceStep

Conclusion "有限個の選択関数の存在：数学的帰納法を証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 基底段階と帰納段階を自然数の帰納原理に渡します。 Lean：`exact Nat.rec (motive := fun k => ∀ A : Fin k → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin k → α, TextII.IsChoiceFunction A c) TextII.finiteChoiceZero TextII.finiteChoiceStep n`"
