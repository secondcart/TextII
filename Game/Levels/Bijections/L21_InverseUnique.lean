import Game.Topics.Bijections

World "Bijections"
Level 21
Title "逆写像の一意性"

Introduction "
f の左逆写像 g と右逆写像 h が別々に与えられました。両者は違う写像になり得るでしょうか。任意の y に対して `g (f (h y))` を内側と外側のどちらからでも簡単にできることに注目します。
"

/-- 逆写像の一意性。 -/
Statement {α β : Type*} (f : α → β) (g h : β → α) (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h := by
  Hint "任意の y について {g} y = {h} y を証明します。"
  Hint (hidden := true) "入力例　`funext y`"
  funext y
  Hint (strict := true) "{g} が左逆写像であることを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hl : Function.LeftInverse {g} {f} := TextII.leftFromComp {hg}`"
  have hl : Function.LeftInverse g f := TextII.leftFromComp hg
  Hint (strict := true) "{h} が右逆写像であることを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hr : Function.RightInverse {h} {f} := TextII.rightFromComp {hh}`"
  have hr : Function.RightInverse h f := TextII.rightFromComp hh
  Hint (strict := true) "左逆の条件を入力 {h} {y} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : {g} ({f} ({h} {y})) = {h} {y} := {hl} ({h} {y})`"
  have heq : g (f (h y)) = h y := hl (h y)
  Hint "{f} ({h} {y}) を {y} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hr} {y}] at {heq}`"
  rw [hr y] at heq
  Hint "{g} {y} = {h} {y} が得られました。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.bijectiveIffInverse

Conclusion "
### 紙の証明
y を任意に取ります。一方の逆写像 h により y = f(h(y)) です。これを g に入れ、g が左逆であることを使えば g(y) = g(f(h(y))) = h(y) です。よって二つの逆写像は一致します。
"
