import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 21
Title "三元集合の冪集合に二元集合が属する"

Introduction "
`TextII.Letter` は a,b,c の三つの異なる元を持つ型、`TextII.letters` はそれらを集めた有限集合です。第8・9問の方法で、a と c の二元集合がこの冪集合に属することを確かめましょう。所属条件の選言でどの枝に進むかを考えます。

二つの候補を一つずつ調べる練習です。この問題では `decide` を使わずに進めましょう。
"

/-- 三元集合の冪集合に二元集合が属する。 -/
Statement : ({TextII.Letter.a, TextII.Letter.c} : Finset TextII.Letter) ∈ TextII.letters.powerset := by
  Hint "冪集合への所属を包含に直します。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_powerset]`"
  rw [Finset.mem_powerset]
  Hint "二元集合の任意の元を取り、その所属を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "二元集合の所属を二つの等号に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_singleton] at {hx}`"
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  Hint "与えられた選言を分けて、どちらの元でも三元集合に入ることを示します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ha | hc`"
  rcases hx with ha | hc
  Hint "第一の枝で得られた等号によって元を置換します。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "三元集合の定義を開き、列挙を確認します。"
  Hint (hidden := true) "入力例　`unfold TextII.letters`"
  unfold TextII.letters
  Hint "先頭の元との等号か、残った集合への所属かに分けます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert]`"
  rw [Finset.mem_insert]
  Hint "選言の先頭の候補を示しましょう。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "同じ文字の等号です。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl
  Hint "第二の枝で得られた等号によって元を置換します。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "三元集合の列挙を表示します。"
  Hint (hidden := true) "入力例　`unfold TextII.letters`"
  unfold TextII.letters
  Hint "列挙への所属を等号の選言に書き換えます。"
  Hint (hidden := true) "入力例　`rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]`"
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  Hint "先頭の候補でない方を選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "残った候補のどちらかを選びます。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "同じ文字の等号が残りました。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.Letter TextII.letters

DisabledTactic decide

Conclusion "
### 紙の証明
二元集合の任意の元は a または c です。a は三元集合の最初の候補、c は最後の候補に一致します。両方の枝で所属を示したので二元集合は部分集合であり、冪集合の元です。
"
