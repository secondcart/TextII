import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 44
Title "総仕上げ：自作の加法は通常の加法と一致する"

Introduction "再帰は関数の定義、数学的帰納法は命題の証明です。二つの加法の一致を帰納法で示します。"

/-- 総仕上げ：自作の加法は通常の加法と一致する。 -/
Statement (n k : ℕ) : TextII.addRec n k = n + k := by
  Hint "基底段階と帰納段階を自然数の帰納原理で組み合わせます。"
  Hint (hidden := true) "入力例：`exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k`。変数名は画面に合わせてください。"
  exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k

NewTheorem TextII.addRecEqStep TextII.addRecEq

Conclusion "総仕上げ：自作の加法は通常の加法と一致するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 基底段階と帰納段階を自然数の帰納原理で組み合わせます。 Lean：`exact Nat.rec (motive := fun j => TextII.addRec n j = n + j) (TextII.addRecEqZero n) (TextII.addRecEqStep n) k`"
