import Game.Levels.Maps.L01_SquareValue
import Game.Levels.Maps.L02_SquareOpposite
import Game.Levels.Maps.L03_GraphMembership
import Game.Levels.Maps.L04_GraphUnique
import Game.Levels.Maps.L05_FiniteCard
import Game.Levels.Maps.L06_FunctionCard
import Game.Levels.Maps.L07_FourFunctions
import Game.Levels.Maps.L08_Alternating
import Game.Levels.Maps.L09_Triple
import Game.Levels.Maps.L10_FunctionExt
import Game.Levels.Maps.L11_EmptyFunction
import Game.Levels.Maps.L12_RangeMembership
import Game.Levels.Maps.L13_SquareRange
import Game.Levels.Maps.L14_Codomain
import Game.Levels.Maps.L15_AbsSqrt
import Game.Levels.Maps.L16_EvaluateEquality
import Game.Levels.Maps.L17_Identity
import Game.Levels.Maps.L18_Restriction
import Game.Levels.Maps.L19_ImageMembership
import Game.Levels.Maps.L20_RangeRestrict
import Game.Levels.Maps.L21_Composition
import Game.Levels.Maps.L22_SquareAfterAdd
import Game.Levels.Maps.L23_AddAfterSquare
import Game.Levels.Maps.L24_Noncommuting
import Game.Levels.Maps.L25_CompositionAssoc
import Game.Levels.Maps.L26_LeftIdentity
import Game.Levels.Maps.L27_RightIdentity
import Game.Levels.Maps.L28_ShiftedRange
import Game.Levels.Maps.L29_ShiftedRestrictedRange
import Game.Levels.Maps.L30_ShiftedCollision
import Game.Levels.Maps.L31_RestrictedNoCollision
import Game.Levels.Maps.L32_AddAfterDouble
import Game.Levels.Maps.L33_DoubleAfterAdd
import Game.Levels.Maps.L34_DifferentCompositions

World "Maps"
Title "第13回　写像"
Introduction "
実数を二乗する規則が同じでも、出力の行き先を実数全体とするか、非負の実数に限るかで何が変わるでしょうか。逆に、入力を非負の実数に限ると、得られる値は減るでしょうか。

写像 `f : α → β` の定義域 α、終域 β、各入力への値の割り当てを区別します。入力を固定してグラフを読み、出力を固定して像を調べ、最後に二つの写像をつなぐ順序を比べます。

入力の候補や反例は、まず自分で探してみましょう。入力例と異なる正しい選び方もあります。その場合、続きのヒントが表示されないことがあります。
"
Conclusion "
### 入力から見るグラフ、出力から見る像
写像を指定するのは定義域・終域・対応の三つです。グラフで入力 a を固定すれば相手は `f a` だけです。出力 y を固定したとき、対応する入力が一つでもあれば y は像に入ります。平方写像の終域を非負の実数に替えると、実数として得られる値は同じまま、像が終域全体になります。

### 写像が等しいことと異なること
`funext x` で任意の x における値の一致を示すと、二つの写像は等しいと分かります。逆に `h : f = g` からは `congrFun h x` で値の等式が得られます。値が異なる入力が一つでもあれば、それが反例になります。

### 合成の順序
`g ∘ f` は f を先に計算します。三つの写像をつなぐときは括弧を付け替えられますが、二乗と加算の例のように、作用する順序を入れ替えると結果が変わることがあります。

### 制限と単射
定義域を S に制限した写像の像は、元の写像による S の像です。x² − 1 の例では、入力を非負に限っても像は [−1, ∞) のままで、異なる入力が同じ値を取ることはなくなりました。この性質が第14回で学ぶ単射です。

この回では、必要な入力を具体的に作り、写像が異なることも反例を一つ挙げて示しました。これらの証明で排中律による場合分けは使いませんでした。
"
