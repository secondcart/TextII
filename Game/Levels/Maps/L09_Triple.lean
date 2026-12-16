import Game.Topics.Maps

World "Maps"
Level 9
Title "有限列を写像として表す"

Introduction "
triple : Fin 3 → ℕ は列 (10,11,12) です。添字1は第二項を指します。
"

/-- 有限列を写像として表す。 -/
Statement : TextII.triple 1 = 11 := by
  Hint (strict := true) "有限列の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.triple`"
  unfold TextII.triple
  Hint (strict := true) "有限型の値を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

NewDefinition TextII.triple

Conclusion "
### 紙の証明
この三項の列は、添字 i の値に 10 を加える関数である。添字は 0 から始まるので、1 は二番目の項を指定する。その値は 1+10 = 11 になる。
"
