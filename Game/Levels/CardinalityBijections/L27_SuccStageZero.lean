import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 27
Title "自然数の例：A₀ は0だけ"

Introduction "Lean の自然数は0始まりです。教科書の正の自然数の例を1だけずらしています。"

/-- 自然数の例：A₀ は0だけ。 -/
Statement : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の自然数 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "出発点と一点集合の定義を展開します。"
  Hint (hidden := true) "入力例：`change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0`。変数名は画面に合わせてください。"
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  Hint "同値を二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "a に前の自然数がないと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "a が0でないと仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint "前の自然数が存在することを示せば矛盾します。"
  Hint (hidden := true) "入力例：`apply h`。変数名は画面に合わせてください。"
  apply h
  Hint "a-1 を選び、後続が a になることを示します。"
  Hint (hidden := true) "入力例：`exact ⟨a - 1, by omega⟩`。変数名は画面に合わせてください。"
  exact ⟨a - 1, by omega⟩
  Hint "a=0 と原像の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h ha`。変数名は画面に合わせてください。"
  intro h ha
  Hint "後続が a となる b を取り出します。"
  Hint (hidden := true) "入力例：`rcases ha with ⟨b, hb⟩`。変数名は画面に合わせてください。"
  rcases ha with ⟨b, hb⟩
  Hint "後続が0になることはないので矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.schroederBernstein

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の自然数 a を取ります。 Lean：`intro a`\n3. 定義上等しい具体的な式に読み替える。 出発点と一点集合の定義を展開します。 Lean：`change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0`\n4. 結論を構成する条件を個別に示す。 同値を二方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 a に前の自然数がないと仮定します。 Lean：`intro h`\n6. 結論の否定を仮定して矛盾を導く。 a が0でないと仮定します。 Lean：`by_contra hn`\n7. 結論を導く定理の前提を新たな目標とする。 前の自然数が存在することを示せば矛盾します。 Lean：`apply h`\n8. 得られた証明を現在の結論に適用する。 a-1 を選び、後続が a になることを示します。 Lean：`exact ⟨a - 1, by omega⟩`\n9. 仮定を置くか、任意の対象を固定する。 a=0 と原像の存在を仮定します。 Lean：`intro h ha`\n10. 仮定を分解し、必要な証人や条件を取り出す。 後続が a となる b を取り出します。 Lean：`rcases ha with ⟨b, hb⟩`\n11. 整数・自然数の線形算術を確認する。 後続が0になることはないので矛盾します。 Lean：`omega`"
