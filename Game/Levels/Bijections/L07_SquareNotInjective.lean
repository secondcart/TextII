import Game.Topics.Bijections

World "Bijections"
Level 7
Title "平方写像は単射でない"

Introduction "
第6問の等式は、単射性を否定するのにどう使えるでしょうか。もし単射なら、等しい出力から入力について何が言えるか考えます。
"

/-- 平方写像は単射でない。 -/
Statement : ¬ Function.Injective TextII.squareMap := by
  Hint "平方写像が単射だと仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "第6問で示した出力の等号 `TextII.squareEqualValues` を {hf} に渡して入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad := {hf} TextII.squareEqualValues`"
  have hbad := hf TextII.squareEqualValues
  Hint "得られた入力の等式 {hbad} を数値計算で確かめましょう。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.squareEqualValues

Conclusion "
### 証明を振り返る
単射と仮定すると、平方の等しい 1 と −1 が等しいことになります。この矛盾から実数全体での単射性が否定されます。
"
