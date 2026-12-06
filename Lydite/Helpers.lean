namespace Lydite

-- Not String names: a misspelled helper would compile and fail only when the Ruby runs.
inductive Helper where
  | ctor | tag
  deriving BEq, Repr

namespace Helper

def all : List Helper := [.ctor, .tag]

def deps : Helper → List Helper
  | .ctor | .tag => []

-- Not a separate runtime file: generated Ruby carries only the helpers it uses.
def code : Helper → String
  | .ctor => "    # Not a Data: IR may write fields of a constructor it owns.
    class Ctor
      attr_accessor :tag
      attr_reader :objs, :scalars

      def initialize(tag, objs)
        @tag = tag
        @objs = objs
        @scalars = {}
      end

      def ==(other)
        other.is_a?(Ctor) && tag == other.tag && objs == other.objs && scalars == other.scalars
      end
      alias eql? ==

      def hash = [tag, objs, scalars].hash

      def inspect = \"#<ctor #{tag} #{objs.inspect}#{scalars.empty? ? \"\" : \" #{scalars.inspect}\"}>\"
    end
"
  | .tag => "    def tag(x) = x.is_a?(Integer) ? x : x.tag
"

-- Not `partial`: `all.length` rounds always reach the fixpoint.
def close (hs : List Helper) : List Helper :=
  Nat.repeat (fun acc => (acc ++ acc.flatMap deps).eraseDups) all.length hs

def emit (hs : List Helper) : String :=
  let used := close hs
  let code := all.filter used.contains |>.map code
  if code.isEmpty then "" else "  module Lydite\n    extend self\n\n" ++ "\n".intercalate code ++ "  end\n"

end Helper

end Lydite
