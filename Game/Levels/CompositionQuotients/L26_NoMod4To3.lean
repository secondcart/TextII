import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 26
Title "指定された法4から法3への写像は存在しない"

Introduction "
法4から法3への写像すべてが存在しないのではなく、同じ整数の代表元を対応させる指定の式が不可能です。
"

/-- 指定された法4から法3への写像は存在しない。 -/
Statement : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  Hint (strict := true) "条件を満たす写像の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "写像 F と値についての条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨F, hF⟩`"
  rcases h with ⟨F, hF⟩
  Hint (strict := true) "法3で0と4が等しいことを示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.q3ZeroNeFour`"
  apply TextII.q3ZeroNeFour
  Hint (strict := true) "法4の等号の両辺に {F} を適用します。途中で使う `{F} (TextII.qmod 4 0) = {F} (TextII.qmod 4 4)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := congrArg {F} TextII.q4ZeroEqFour`"
  have heq := congrArg F TextII.q4ZeroEqFour
  Hint (strict := true) "指定された対応に従って出力を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hF} 0, {hF} 4] at {heq}`"
  rw [hF 0, hF 4] at heq
  Hint (strict := true) "目標は `TextII.qmod 3 0 = TextII.qmod 3 4` です。得られた等号を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.q3ZeroNeFour

Conclusion "
### 紙の証明
0 と 4 は法 4 では同じ類を表します。写像なら同じ入力を同じ出力に送らなければなりません。しかし法 3 では 0 と 4 の類は違うので、指定した写像は作れません。
"
