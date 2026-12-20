import Game.Topics.Maps

World "Maps"
Level 9
Title "有限列を写像として表す"

Introduction "
第8問の添字を有限型に替えると、有限列を表せます。`TextII.triple : Fin 3 → ℕ` は添字の値に 10 を足す列です。添字 1 は何番目の項でしょうか。
"

/-- 有限列を写像として表す。 -/
Statement : TextII.triple 1 = 11 := by
  Hint "有限列の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.triple`"
  unfold TextII.triple
  Hint "有限型の値を計算します。"
  Hint (hidden := true) "入力例　`decide`"
  decide

NewDefinition TextII.triple

Conclusion "
### 紙の証明
この列は添字の値に 10 を加えます。添字は 0 から始まるので、1 が指定するのは第2項です。その値は 1 + 10 = 11 です。
"
