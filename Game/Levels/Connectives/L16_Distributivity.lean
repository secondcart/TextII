import Game.Topics.Connectives

World "Connectives"
Level 16
Title "分配法則"

Introduction "
命題変数が三つなので、真理値表は8行あります。まず紙で P,Q,R の真偽を8通り並べ、左右の真理値が一致することを確かめましょう（紙の課題はクリア判定外）。Leanでは連言・選言の構造を利用した証明を行います。

逆向きで選言を組に入れるとき、`Or.inl hq` は Q の証明から、`Or.inr hr` は R の証明から、それぞれ Q ∨ R の証明を作ります。
"

/-- 分配法則。 -/
Statement (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  Hint (strict := true) "共通の P を両方の候補に付ける向きと、取り出す向きを示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず P が真で、Q か R の少なくとも一方も真だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "両方の候補で使う P を、場合分けする選言から取り出しておきます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hp, hqr⟩`"
  rcases h with ⟨hp, hqr⟩
  Hint (strict := true) "Q が分かる場合と R が分かる場合に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hqr} with hq | hr`"
  rcases hqr with hq | hr
  Hint (strict := true) "Q が分かったので、P と Q を組にする左側を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "共通の P の証明と、この場合に得た {hq} を並べれば必要な連言になります。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hp}, {hq}⟩`"
  exact ⟨hp, hq⟩
  Hint (strict := true) "R が分かる場合には、P と R を組にする右側を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  exact ⟨hp, hr⟩
  Hint (strict := true) "逆向きでは、二種類の連言のどちらかが真と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの連言から出発するかで、最後の選言の選び方が変わります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with hpq | hpr`"
  rcases h with hpq | hpr
  Hint (strict := true) "左の連言から、共通の P ともう一つの Q を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpq} with ⟨hp, hq⟩`"
  rcases hpq with ⟨hp, hq⟩
  Hint (strict := true) "P をそのまま残し、Q を内側の選言の左に入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hp}, Or.inl {hq}⟩`"
  exact ⟨hp, Or.inl hq⟩
  Hint (strict := true) "右の連言から取り出すのは P と R です。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hpr} with ⟨hp, hr⟩`"
  rcases hpr with ⟨hp, hr⟩
  Hint (strict := true) "今度は P を残し、R を内側の選言の右に入れます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hp}, Or.inr {hr}⟩`"
  exact ⟨hp, Or.inr hr⟩

NewTheorem Or.inl Or.inr

Conclusion "
### 紙の証明
左辺から P を残し、Q と R の場合に分けて P をそれぞれに添えます。逆に二つの連言のどちらを得ても P は取り出せ、残った成分から Q または R が従います。
"
