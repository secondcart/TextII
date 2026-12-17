import Game.Topics.Connectives

World "Connectives"
Level 16
Title "分配法則"

Introduction "
共通の条件 `P` を、選言の二つの側にそれぞれ付けても意味が変わらないことを証明します。紙では `P`、`Q`、`R` の真偽を8通り並べ、左右の真理値を比較してみましょう。Lean では連言と選言の構造を使います。

逆向きで、`Or.inl hq` は `Q` の証明から、`Or.inr hr` は `R` の証明から、それぞれ `Q ∨ R` の証明を作ります。
"

/-- 分配法則。 -/
Statement (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  Hint "共通の P を両方の候補に付ける向きと、取り出す向きを示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず P が真で、Q か R の少なくとも一方も真だと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "連言から、共通の `{P}` と、場合分けに使う選言 `{Q} ∨ {R}` を取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨hp, hqr⟩`"
  rcases h with ⟨hp, hqr⟩
  Hint "Q が分かる場合と R が分かる場合に分けます。"
  Hint (hidden := true) "入力例　`rcases {hqr} with hq | hr`"
  rcases hqr with hq | hr
  Hint "Q が分かったので、P と Q を組にする左側を選びます。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "共通の P の証明と、この場合に得た {hq} を並べれば必要な連言になります。"
  Hint (hidden := true) "入力例　`exact ⟨{hp}, {hq}⟩`"
  exact ⟨hp, hq⟩
  Hint "R が分かる場合には、P と R を組にする右側を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨hp, hr⟩
  Hint "逆向きでは、二種類の連言のどちらかが真と仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "どちらの連言から出発するかで、最後の選言の選び方が変わります。"
  Hint (hidden := true) "入力例　`rcases {h} with hpq | hpr`"
  rcases h with hpq | hpr
  Hint "左の連言から、共通の P ともう一つの Q を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint "P をそのまま残し、Q を内側の選言の左に入れます。"
  Hint (hidden := true) "入力例　`exact ⟨{hp}, Or.inl {hq}⟩`"
  exact ⟨hp, Or.inl hq⟩
  Hint "右の連言から取り出すのは P と R です。"
  Hint (hidden := true) "入力例　`rcases {hpr} with ⟨hp, hr⟩`"
  rcases hpr with ⟨hp, hr⟩
  Hint "今度は P を残し、R を内側の選言の右に入れます。"
  Hint (hidden := true) "入力例　`exact ⟨{hp}, Or.inr {hr}⟩`"
  exact ⟨hp, Or.inr hr⟩

NewTheorem Or.inl Or.inr

Conclusion "
### 紙の証明
`P ∧ (Q ∨ R)` から、まず `P` と `Q ∨ R` を取り出します。`Q` の場合は `P ∧ Q`、`R` の場合は `P ∧ R` が得られるので、右辺が成り立ちます。

逆に、`P ∧ Q` と `P ∧ R` のどちらの場合も `P` が得られます。もう一方の成分から `Q ∨ R` を作れば、左辺が成り立ちます。どちらの向きも、与えられた選言を分けるだけで証明できました。

### 紙で考える課題
`P`、`Q`、`R` の真偽を8通り並べて、`P ∧ (Q ∨ R)` と `(P ∧ Q) ∨ (P ∧ R)` の真理値表を作りましょう。左右の列は全行で一致しますか。
"
