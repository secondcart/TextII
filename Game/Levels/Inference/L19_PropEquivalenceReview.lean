import Game.Topics.Inference

World "Inference"
Level 19
Title "Prop 上の同値を証明する"

Introduction "
第18問では `Bool` の四通りの入力で計算結果を比べました。今度は任意の命題 `P`、`Q` について、含意と選言が同値であることを証明します。第4問で練習したのは、この同値のどちらの向きだったでしょうか。
"

/-- Prop 上の同値を証明する。 -/
Statement (P Q : Prop) : (P → Q) ↔ (¬ P ∨ Q) := by
  Hint "第3回で証明した定理の中に、含意を選言で表すこの同値と同じ形のものはありませんか。"
  Hint (hidden := true) "入力例　`exact TextII.impAsOr {P} {Q}`"
  exact TextII.impAsOr P Q

Conclusion "
### 紙の証明
順方向では `P → Q` を仮定し、排中律を使って `P` の真偽で分けます。`P` が成り立てば含意から `Q` を得ます。成り立たなければ `¬ P` を得ます。どちらでも `¬ P ∨ Q` が従います。

逆方向は第4問と同じです。`P` を仮定し、与えられた `¬ P ∨ Q` を分けます。左なら矛盾から `Q` を導き、右ならそのまま `Q` を得ます。こちらに排中律は要りません。

`TextII.impAsOr P Q` の一行で両方向を示せるのは、第3回第3問でこの議論を済ませたからです。
"
