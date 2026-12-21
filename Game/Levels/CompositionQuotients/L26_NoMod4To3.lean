import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 26
Title "指定された法4から法3への写像は存在しない"

Introduction "
法 4 の類から法 3 の類への写像はたくさんあります。例えば決まった一つの類をいつも返せます。では、すべての整数 n について「n の類を n の類に送る」という指定を守れるでしょうか。
"

/-- 指定された法4から法3への写像は存在しない。 -/
Statement : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  Hint "条件を満たす写像の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "写像 F と値についての条件を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨F, hF⟩`"
  rcases h with ⟨F, hF⟩
  Hint "法3で0と4が等しいことを示せば矛盾します。"
  Hint (hidden := true) "入力例　`apply TextII.q3ZeroNeFour`"
  apply TextII.q3ZeroNeFour
  Hint (strict := true) "法4の等号の両辺に {F} を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := congrArg {F} TextII.q4ZeroEqFour`"
  have heq := congrArg F TextII.q4ZeroEqFour
  Hint "指定された対応に従って出力を書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hF} 0, {hF} 4] at {heq}`"
  rw [hF 0, hF 4] at heq
  Hint "目標は `TextII.qmod 3 0 = TextII.qmod 3 4` です。得られた等号を利用します。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.q3ZeroNeFour

Conclusion "
### 紙の証明
0 と 4 は法 4 では同じ類を表します。写像なら同じ入力を同じ出力に送らなければなりません。しかし法 3 では 0 と 4 の類は違うので、指定した写像は作れません。

### 紙で考える課題

正の整数 m, n に対し、すべての整数 a について、法 m の a の類を法 n の a の類に送る写像が存在するための必要十分条件を求めましょう。必要性と十分性を分けて説明してください。
"
