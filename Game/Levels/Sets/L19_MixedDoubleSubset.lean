import Game.Topics.Sets

World "Sets"
Level 19
Title "混合集合：二重の一点集合に対応する部分集合"

Introduction "
第18問では {{1}} そのものを表す二重の一点集合の符号を調べました。今回は、`Set TextII.Obj` 型の一点集合を左辺に置きます。その唯一の元は `TextII.Obj.single (TextII.Obj.num 1)` です。包含では左の集合の各元が右にも属するかを調べます。
"

/-- 混合集合：二重の一点集合に対応する部分集合。 -/
Statement : ({TextII.Obj.single (TextII.Obj.num 1)} : Set TextII.Obj) ⊆ TextII.mixedC := by
  Hint "左の集合の任意の元を取り、`mixedC` にも入ることを目指します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "一元集合に属するという仮定から、元が一重に包んだ 1 と等しいことが分かります。"
  Hint (hidden := true) "入力例　`rw [Set.mem_singleton_iff] at {hx}`"
  rw [Set.mem_singleton_iff] at hx
  Hint "任意に取った元を、分かったばかりの具体的な対象で置き換えます。"
  Hint (hidden := true) "入力例　`subst {x}`"
  subst x
  Hint "`TextII.mixedC` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedC`"
  unfold TextII.mixedC
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "置き換えた元と一致する候補がどちらか確かめて、選言を証明しましょう。"
  Hint (hidden := true) "入力例　`right`"
  right
  Hint "今の等号では両辺が同じ符号です。反射性を使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
左の集合の唯一の元は一重に包んだ 1 の符号で、これは第17問で示したように `TextII.mixedC` の元です。したがって包含が成り立ちます。左の集合 {{1}} を表す二重の符号 `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` は、第18問のとおり `TextII.mixedC` の元ではありません。

### 紙で考える課題
C = {1, {1}} とします。第18問の {{1}} ∉ C と第19問の {{1}} ⊆ C が両立する理由を説明してください。それぞれ何を C の元かどうか調べていますか。Lean の `Obj` の符号と実際の集合の対応も考えてみましょう。
"
