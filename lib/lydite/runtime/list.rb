# frozen_string_literal: true

module Lydite
  module Runtime
    NIL = 0

    def cons(head, tail) = Ctor.new(1, [head, tail])

    def list_to_a(list)
      out = []
      until list == NIL
        out << list.objs[0]
        list = list.objs[1]
      end
      out
    end

    def list_of(items) = items.reverse_each.inject(NIL) { |tail, x| cons(x, tail) }
  end
end
