import Game.Levels.Bijections.L01_InjectiveDefinition
import Game.Levels.Bijections.L02_AffineInjective
import Game.Levels.Bijections.L03_SurjectiveDefinition
import Game.Levels.Bijections.L04_AffineSurjective
import Game.Levels.Bijections.L05_SurjRange
import Game.Levels.Bijections.L06_SquareEqualValues
import Game.Levels.Bijections.L07_SquareNotInjective
import Game.Levels.Bijections.L08_SquareNotSurjective
import Game.Levels.Bijections.L09_AffineBijective
import Game.Levels.Bijections.L10_BijectiveUnique
import Game.Levels.Bijections.L11_AffineLeft
import Game.Levels.Bijections.L12_AffineRight
import Game.Levels.Bijections.L13_ChooseWitness
import Game.Levels.Bijections.L14_InverseRight
import Game.Levels.Bijections.L15_InverseLeft
import Game.Levels.Bijections.L16_InjectiveOfLeft
import Game.Levels.Bijections.L17_SurjectiveOfRight
import Game.Levels.Bijections.L18_LeftFromComp
import Game.Levels.Bijections.L19_RightFromComp
import Game.Levels.Bijections.L20_BijectiveIffInverse
import Game.Levels.Bijections.L21_InverseUnique
import Game.Levels.Bijections.L22_OneToTwoLeft
import Game.Levels.Bijections.L23_OneToTwoNotRight
import Game.Levels.Bijections.L24_DoubleIntInjective
import Game.Levels.Bijections.L25_DoubleIntNotSurjective
import Game.Levels.Bijections.L26_NonnegCodomainEqual
import Game.Levels.Bijections.L27_SquareToNonnegNotInjective
import Game.Levels.Bijections.L28_SquareToNonnegSurjective
import Game.Levels.Bijections.L29_SquareOnNonnegInjective
import Game.Levels.Bijections.L30_SquareOnNonnegSurjective
import Game.Levels.Bijections.L31_SquareOnNonnegBijective
import Game.Levels.Bijections.L32_SquareInverseExists

World "Bijections"
Title "第14回　単射・全射・全単射"
Introduction "
「2 倍する」という同じ規則でも、整数から整数への写像と実数から実数への写像では、出力として指定できる値にどんな違いがあるでしょうか。

一つの出力に対応する入力の個数を数え、単射・全射・全単射を区別します。次に合成の順に注目し、片側だけ元に戻せる場合と両側から元に戻せる場合を比べます。最後に第13回の平方写像を使い、定義域と終域を変えてみましょう。

証人や反例は、入力例を開く前に自分で探してみてください。別の正しい例を選んだ場合、途中からヒントが表示されないことがあります。
"
Conclusion "
### 出力から入力を数える
終域の各 y に対し、`f x = y` となる x が高々一つなら単射、少なくとも一つなら全射、ちょうど一つなら全単射です。整数を 2 倍する写像は単射ですが、奇数が像に入らないため、終域を整数全体とすると全射ではありません。

### どちらから元に戻すか
`g ∘ f = id` なら g で入力を復元できるので f は単射です。`f ∘ g = id` ならどの y にも入力 `g y` があるので f は全射です。`Unit` と `Bool` の例では一方しか成り立ちませんでした。左逆と右逆が両方あれば二つは一致し、全単射の逆写像はただ一つに決まります。

### 平方写像の定義域と終域
実数全体から実数全体への平方写像は、符号の異なる入力が同じ値に写り、負の値には届きません。定義域だけを非負実数にすると単射だけが、終域だけを非負実数にすると全射だけが成り立ちます。両方を非負実数にすれば全単射です。

### 選択公理を使ったところ
第13・14問では `Classical.choose` で各出力に入力を一つずつ選び、全射から右逆写像を作りました。第15問と第20問の順方向、第32問もこの構成を使っています。一次写像では `y ↦ (y − 1) / 2`、非負実数上の平方写像では `y ↦ √y` と具体的に逆写像を指定できるので、原像を選ぶために選択公理を使わずに済みます。

### 次に学べる二つの回

- 第12回「順序関係」も終えたら、[第15回「像と逆像」](../imagespreimages) で、集合を写して元に戻すときに単射性や全射性がどう働くかを調べます。
- 第11回「同値関係と商集合」も終えたら、[第16回「写像の合成と商集合」](../compositionquotients) で、同じ値を取る入力をまとめると全単射を作れる理由を考えます。
"
